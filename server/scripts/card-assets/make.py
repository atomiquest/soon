"""Makes the files server/src/card.ts draws a market's share card from:
  server/public/card-base.png    the fixed part of a market's card (logo, buttons, ball), from base.html through headless Chrome
  server/public/card-season.png  the fixed part of a season's results card
  server/public/card-ball.png    the fixed part of the card for one answer of the ball
  server/public/card-glyphs.png  the letters, as a grey picture, with card-glyphs.json saying where each one is
Run it again only if the card's look changes. Needs Pillow, Chrome and the @fontsource packages
(npm i @fontsource/inter-tight @fontsource/jetbrains-mono) in the folder given as FONTS.
    python3 make.py /path/to/node_modules/@fontsource
"""
import json, os, subprocess, sys
from PIL import Image, ImageDraw, ImageFont
here = os.path.dirname(os.path.abspath(__file__)); pub = os.path.join(here, '..', '..', 'public'); fonts = sys.argv[1]
html = open(os.path.join(here, 'base.html')).read().replace('FONTS', 'file://' + fonts).replace('BALL', 'file://' + os.path.abspath(os.path.join(pub, 'ball-cut.webp')))
open('/tmp/card-base.html', 'w').write(html)
subprocess.run(['google-chrome', '--headless', '--no-sandbox', '--allow-file-access-from-files', '--hide-scrollbars', '--window-size=1200,630', '--screenshot=/tmp/card-base.png', 'file:///tmp/card-base.html'], check=True, capture_output=True)
Image.open('/tmp/card-base.png').convert('RGB').save(os.path.join(pub, 'card-base.png'), optimize=False)
# The season's results card: the same, without the two trade buttons.
season = html.replace('LIVE RUMOR', 'SEASON RESULTS').replace('.btns{', '.btns{display:none!important;').replace('.note{position:absolute;left:512px;', '.note{position:absolute;left:60px;')
open('/tmp/card-season.html', 'w').write(season)
subprocess.run(['google-chrome', '--headless', '--no-sandbox', '--allow-file-access-from-files', '--hide-scrollbars', '--window-size=1200,630', '--screenshot=/tmp/card-season.png', 'file:///tmp/card-season.html'], check=True, capture_output=True)
Image.open('/tmp/card-season.png').convert('RGB').save(os.path.join(pub, 'card-season.png'), optimize=False)
# The ball's answer card: no buttons, a bigger ball. Its window is emptied by card.ts when there is a word to show.
ball = html.replace('LIVE RUMOR', 'THE BALL HAS SPOKEN').replace('.btns{', '.btns{display:none!important;').replace('.note{position:absolute;left:512px;', '.note{position:absolute;left:60px;').replace('Play money.', "Can't decide? Ask the ball. Play money.").replace('.ball{position:absolute;right:36px;top:150px;width:330px;height:330px}', '.ball{position:absolute;right:30px;top:112px;width:400px;height:400px}')
assert ball.count('400px') == 2
open('/tmp/card-ball.html', 'w').write(ball)
subprocess.run(['google-chrome', '--headless', '--no-sandbox', '--allow-file-access-from-files', '--hide-scrollbars', '--window-size=1200,630', '--screenshot=/tmp/card-ball.png', 'file:///tmp/card-ball.html'], check=True, capture_output=True)
Image.open('/tmp/card-ball.png').convert('RGB').save(os.path.join(pub, 'card-ball.png'), optimize=False)

CHARS = ''.join(chr(c) for c in range(32, 127)) + '“”‘’…—–·'
SETS = {'quote': (700, 46), 'rule': (600, 31), 'ticker': (800, 46), 'small': (600, 24), 'shout': (800, 68), 'window': (800, 30)}
W = 1024; x = y = 2; row = 0; out = {}; boxes = []
for name, (weight, size) in SETS.items():
    f = ImageFont.truetype(f'{fonts}/inter-tight/files/inter-tight-latin-{weight}-normal.woff2', size)
    asc, desc = f.getmetrics(); glyphs = {}
    for ch in CHARS:
        adv = f.getlength(ch); bb = f.getbbox(ch)
        if not bb or bb[2] <= bb[0] or bb[3] <= bb[1]: glyphs[ch] = [0, 0, 0, 0, 0, 0, round(adv, 2)]; continue
        w, h = bb[2] - bb[0] + 2, bb[3] - bb[1] + 2
        if x + w + 2 > W: x = 2; y += row + 2; row = 0
        boxes.append((f, ch, x, y, bb)); glyphs[ch] = [x, y, w, h, bb[0] - 1, bb[1] - 1, round(adv, 2)]
        x += w + 2; row = max(row, h)
    out[name] = {'size': size, 'ascent': asc, 'line': round(size * 1.22), 'glyphs': glyphs}
atlas = Image.new('L', (W, y + row + 2), 0); d = ImageDraw.Draw(atlas)
for f, ch, gx, gy, bb in boxes: d.text((gx - bb[0] + 1, gy - bb[1] + 1), ch, font=f, fill=255)
atlas.save(os.path.join(pub, 'card-glyphs.png'), optimize=False)
json.dump(out, open(os.path.join(pub, 'card-glyphs.json'), 'w'), ensure_ascii=False, separators=(',', ':'))
print('base', os.path.getsize(os.path.join(pub, 'card-base.png')), 'glyphs', atlas.size, os.path.getsize(os.path.join(pub, 'card-glyphs.png')))
