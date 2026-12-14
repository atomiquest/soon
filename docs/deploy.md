# Putting S👀N lite on a real address

The game is one container (`Dockerfile`): the Lean engine and the Node server. Any host that runs a container
and gives it a public address will do. This page is the free route on Render, which needs no card. It has not
been run on Render yet; the container itself is built and checked by the `image` workflow.

## What a free host means

- **It sleeps.** After 15 minutes with no visitor the service stops; the next visitor waits about a minute.
- **Its disk is wiped** on every sleep, restart and deploy. So the saved game is kept in a private GitHub
  repository instead (`server/src/store.ts`) and fetched at start.
- **Time keeps running while it sleeps.** The clock is the real time since the game began, so a market still
  closes 12 hours after it opened, and the first visitor after a sleep sees it caught up.

A paid instance with a disk (a few dollars a month on most hosts) needs none of this: mount a disk at `/data`
and leave the two `SOON_STORE_*` variables unset.

## Steps (about 10 minutes, all in the browser)

1. **A repository for the saved game.** On GitHub, create a new *private* repository, for example
   `soon-data`, with a README so it is not empty. Do not use the code repository: every save is a commit, and
   commits to the code repository would redeploy the site.
2. **A token for it.** GitHub → Settings → Developer settings → Fine-grained tokens → Generate new token.
   Repository access: only `soon-data`. Permissions: Contents, read and write. Nothing else. Copy the token;
   it goes only into Render's settings in step 4, never into chat or a file.
3. **Render.** Sign in at render.com with GitHub, choose New → Blueprint, and pick the `soon` repository
   (grant Render access to it when asked). It reads `render.yaml`.
4. **Fill in the two values it asks for:** `SOON_STORE_REPO` = `yourname/soon-data`, `SOON_STORE_TOKEN` = the
   token. Apply. The first build compiles Lean and takes several minutes.
5. **Your moderator key.** In the service's Environment page, reveal `SOON_ADMIN`. Open
   `https://<your-service>.onrender.com/#admin` and enter it; the browser tab remembers it.

After that, every merge to `main` redeploys by itself, and the game carries on from the saved copy.

## Limits to know

- One running copy per data repository. Two would overwrite each other's saves.
- The whole log is uploaded on each save (a few seconds after a change). Fine for a game among friends.
- If GitHub cannot be reached at start, the server refuses to start instead of beginning an empty game.
- Sign-up is a name and nothing else, and there is no protection against a flood of sign-ups yet. Share the
  address with people you know.
