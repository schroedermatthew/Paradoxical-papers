"""Draw the two paths used in Lemma 5(d) in vector and raster formats."""
from pathlib import Path

import fitz
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

OUT = Path(__file__).resolve().parent / 'figures'
INK = '#143446'
TOP = '#007060'
BOTTOM = '#98460C'


def draw():
    OUT.mkdir(exist_ok=True)
    mpl.rcParams.update({'pdf.fonttype': 42, 'font.size': 13})
    fig, ax = plt.subplots(figsize=(7.6, 2.72))
    fig.subplots_adjust(left=0, right=1, top=1, bottom=0)
    ax.set(xlim=(0, 760), ylim=(0, 272))
    ax.set_axis_off()
    ax.add_patch(FancyBboxPatch((10, 9), 301, 254, boxstyle='round,pad=0,rounding_size=15',
                                facecolor='#EAF4F2', edgecolor='#92B9B2', linewidth=1))
    ax.text(31, 227, r'$F_t(y)\cup\{y\}$', color=INK, fontsize=14)
    ax.text(534, 232, r'Suffix of $r$ after $r_j$', ha='center', color=INK)
    ax.text(534, 18, r'The two paths meet at $r_n$', ha='center', color=INK)
    y, exit_point, w = (56, 133), (252, 192), (252, 74)
    v, target = (436, 74), (680, 133)

    def route(points, color, dashed=False):
        ax.plot(*zip(*points), lw=2.25, color=color, ls=(0, (4, 2)) if dashed else '-',
                solid_capstyle='round', solid_joinstyle='round')
        start, end = points[-2:]
        ax.annotate('', xy=end, xytext=start, arrowprops=dict(
            arrowstyle='-|>', color=color, mutation_scale=17, linewidth=2, shrinkB=6,
            linestyle='none'))

    route([y, (148, 192), exit_point], TOP)
    route([exit_point, (551, 192), target], TOP)
    route([y, (148, 74), w], BOTTOM, True)
    route([w, v], BOTTOM, True)
    route([v, (551, 74), target], BOTTOM, True)
    for x, level, label in [(177, 210, r'$\leq q$'), (177, 37, r'$\leq q$'),
                            (410, 155, r'$n-j$'), (345, 90, r'$1$'),
                            (521, 90, r'$|r|-n$')]:
        ax.text(x, level, label, color=TOP if level > 130 else BOTTOM, ha='center')
    for (x, level), name, dx, dy in [(y, r'$y$', -19, 0), (exit_point, r'$r_j$', 0, 26),
                                     (w, r'$w$', 0, -25), (v, r'$v$', 0, -25),
                                     (target, r'$r_n$', 29, 0)]:
        ax.plot(x, level, 'o', markersize=8, mec=INK, mew=1.55,
                mfc=INK if x == 680 else 'white', zorder=4)
        ax.text(x+dx, level+dy, name, color=INK, ha='center', va='center', fontsize=15)
    dest = OUT / 'family.pdf'
    fig.savefig(dest, metadata={'CreationDate': None, 'Title': 'Two paths to a suffix vertex'})
    plt.close(fig)
    with fitz.open(dest) as pdf:
        pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False).save(OUT / 'family.png')


if __name__ == '__main__':
    draw()
