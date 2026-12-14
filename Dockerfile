# S👀N lite as one container: the Lean engine built from source, and the Node server that talks to it.
#   docker build -t soon . && docker run -p 8787:8787 -e SOON_ADMIN=choose-a-key soon

# ---- 1. build the engine ----
FROM debian:bookworm-slim AS engine
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates git && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /src
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY Soon ./Soon
COPY SoonEngine.lean Program.lean LimbsProgram.lean ./
RUN lake build soon-engine

# ---- 2. the server ----
FROM node:22-bookworm-slim
ENV NODE_ENV=production SOON_ENGINE=/app/soon-engine SOON_DATA=/data SOON_SPEED=1
WORKDIR /app/server
COPY --from=engine /src/.lake/build/bin/soon-engine /app/soon-engine
COPY server/package.json ./
COPY server/src ./src
COPY server/public ./public
RUN mkdir -p /data && chown -R node:node /data
USER node
EXPOSE 8787
# The host's PORT is used when set (see main.ts); otherwise 8787.
CMD ["node", "src/main.ts"]
