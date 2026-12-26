"""Schematic decision tree for three calendar slots."""

from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

image = Image.new('RGB', (2100, 570), '#f6f8f9')
draw = ImageDraw.Draw(image)
ink, teal, rust = '#142e46', '#007470', '#ad4529'


def label(x, y, s, color=ink, bold=False):
    name = 'Arial Bold' if bold else 'Arial'
    path = '/System/Library/Fonts/Supplemental/' + name + '.ttf'
    if not Path(path).exists():
        path = 'DejaVuSans-Bold.ttf' if bold else 'DejaVuSans.ttf'
    font = ImageFont.truetype(path, 46 if bold else 42)
    draw.text((x, y), s, font=font, fill=color, anchor='mm')


def row(y, dates, color):
    draw.line((485, y, 1970, y), fill='#aab9c1', width=5)
    for x in dates:
        draw.ellipse((x-17, y-17, x+17, y+17), fill=color)


label(1050, 55, 'Three dates including expiry', bold=True)
label(200, 165, 'Preset', bold=True)
row(165, (780, 1375, 1970), ink)
label(780, 118, 'first')
label(1375, 118, 'second')
label(1970, 118, 'expiry')
draw.line((60, 225, 2040, 225), fill='#c6d5da', width=3)
label(200, 346, 'Adaptive', teal, True)
label(200, 410, 'if continuing')
for y, x, color, name in [(304, 1020, rust, 'near boundary'),
                           (466, 1590, teal, 'farther away')]:
    row(y, (780, x, 1970), color)
    draw.line((780, y, x, y), fill=color, width=9)
    label(600, y+52, name, color)
    label(x+90, y+52, 'next date', color)
    label(1970, y+52, 'expiry', color)
draw.line((780, 304, 780, 466), fill=ink, width=4)
label(1050, 407, 'same first date', ink)
image.save(Path(__file__).with_name('calendar.png'), dpi=(330, 330))
