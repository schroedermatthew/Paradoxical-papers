"""Recreate the six mathematical figures. No external data or fonts required."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Ellipse
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,
                     'mathtext.fontset':'dejavusans','pdf.fonttype':42})
DEST=Path(__file__).resolve().parent/'figures'
DEST.mkdir(exist_ok=True)
ink='#173448'
sea='#03675f'
rust='#a4411a'
pale='#d9efeb'
peach='#fbe9da'
light='#e9eff2'

def start(height):
    global ax,fig
    fig=plt.figure(figsize=(6.05,height*.605))
    ax=fig.add_axes([0,0,1,1],xlim=(0,10),ylim=(0,height))
    ax.axis('off')
def save(name):
    fig.savefig(DEST/(name+'.png'),dpi=245,facecolor='white')
    fig.savefig(DEST/(name+'.pdf'),metadata={'CreationDate':None})
    plt.close(fig)
def box(x,y,w,h,fill=pale):
    ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0.01,rounding_size=0.11',
                                facecolor=fill,edgecolor='none',zorder=0))
def label(x,y,s,c=ink,size=9,bold=False):
    ax.text(x,y,s,ha='center',va='center',fontsize=size,color=c,
            weight='bold' if bold else 'normal',zorder=5)
def line(p,q,c=ink,lw=1.4,ls='-'):
    ax.plot(*zip(p,q),lw=lw,ls=ls,c=c,zorder=2,solid_capstyle='round')
def dot(p,c=ink,square=False,empty=False):
    ax.plot(*p,marker='s' if square else 'o',markersize=7.8 if square else 7,
            mec=c,mew=1.3,mfc='white' if empty else c,zorder=4)
def arrow(p,q,c=sea):
    ax.annotate('',xy=q,xytext=p,arrowprops=dict(arrowstyle='-|>',color=c,
                linewidth=1.6,shrinkA=0,shrinkB=0,mutation_scale=12))

def cut():
    start(3.45)
    box(.16,.14,2.65,3.1)
    box(3.1,.14,1.4,3.1,peach)
    box(4.84,1.84,4.94,1.4,light)
    box(4.84,.14,4.94,1.4,light)
    label(1.48,2.87,'Odd component',sea,9,True)
    label(3.8,2.87,'Cut $S$',rust,9,True)
    label(7.32,2.92,'Even component')
    label(7.32,1.23,'Infinite ray')
    a,b,c=(.62,1.56),(2.16,2.25),(2.16,.82)
    d,e=(3.8,2.25),(3.8,.82)
    f,g=(5.48,2.25),(6.5,2.25)
    for p,q in [(a,b),(a,c),(b,c),(b,d),(c,e),(d,f),(f,g)]:line(p,q)
    for p in [a,b,c]:dot(p,sea)
    for p in [d,e]:dot(p,rust,True)
    for p in [f,g]:dot(p)
    v=e
    for x in [5.48,6.5,7.52,8.54]:
        q=(x,.61);line(v,q);dot(q);v=q
    label(9.23,.61,r'$\cdots$',size=14)
    save('cut')

def cells():
    start(3.0)
    box(.1,.12,4.37,2.77,peach);box(4.72,.12,5.15,2.77)
    label(2.3,2.48,'One cell',rust,10,True);label(7.3,2.48,'Two cells',sea,10,True)
    def pair(x,y,c,a,b):
        line((x,y),(x+1.15,y),c,2);dot((x,y),c);dot((x+1.15,y),c)
        label(x-.67,y,a);label(x+1.82,y,b)
    pair(1.7,1.57,rust,'$(C,+)$','$(C,-)$')
    pair(6.72,1.91,sea,'$(x,+)$','$(y,-)$')
    pair(6.72,1.15,sea,'$(x,-)$','$(y,+)$')
    label(2.3,.54,'Both signs forced on $C$')
    label(7.3,.54,'Choose either row')
    save('cells')

def ear():
    start(3.67)
    box(1.16,2.04,7.74,1.45,light)
    box(1.16,.17,7.74,1.29,pale)
    label(.57,2.76,'$E_1$',ink,11);label(.57,.8,'$E_2$',sea,11)
    X=[1.7,3.83,6.17,8.3]
    for y in [2.68,.84]:
        for j in range(3):
            line((X[j],y),(X[j+1],y),sea if j!=1 else ink,3.8 if j!=1 else 1.2)
        for x in X:dot((x,y),ink)
    for x in [1.7,8.3]:line((x,2.68),(x,.84))
    for x,s,t in zip(X,['$u_0$','','','$u_5$'],['$u_1$','$u_2$','$u_3$','$u_4$']):
        label(x,3.12,s);label(x,.44,t)
    arrow((2.08,2.38),(2.08,1.13),rust)
    arrow((7.96,1.13),(7.96,2.38),ink)
    label(3.17,1.76,'Removal',rust,9,True)
    label(7.24,1.76,'Exit',ink,9,True)
    label(5,3.1,'Earlier path')
    save('ears')

def shell():
    start(3.58)
    for x,w,c,s in [(1.45,3.56,pale,'$d<t$'),(5.08,1.14,peach,'$d=t$'),(6.29,3.56,light,'$d>t$')]:
        box(x,.24,w,3.16,c);label(x+w/2,3.02,s,size=10)
    for j,y in enumerate([2.24,1.0]):
        label(.68,y,['Before','After'][j],ink,9,True)
        xvals=[2.1,3.32,4.47,5.65,7.17,9.1]
        for k,(x,u) in enumerate(zip(xvals,xvals[1:])):
            active=(k%2==j)
            line((x,y),(u,y),sea if active else ink,4 if active else 1, '-' if active else '--')
        for k,x in enumerate(xvals):
            exposed=(j==1 and k in (0,5))
            dot((x,y),rust if exposed else ink,empty=exposed)
    label(2.1,1.76,'$x$ in $X$')
    label(2.34,.54,'Exposed',rust,8.5,True);label(8.96,.54,'Exposed',rust,8.5,True)
    save('layer')

def sparse():
    start(3.5)
    box(.16,.13,9.68,1.85,light)
    for x,name in [(2.15,'z'),(7.85,"z'")]:
        ax.add_patch(Ellipse((x,1.04),3.03,1.55,facecolor=pale,ec=sea,lw=1))
        line((x,1.04),(x,2.62),ink)
        dot((x,2.62),rust,True);dot((x,1.04),rust,True)
        label(x+.48,2.68,'$'+name+'$',rust,11)
        label(x+.46,1.4,'$d_{'+name+'}$',rust,10)
        label(x,.59,'Radius $t-1$',sea)
    line((2.15,1.04),(7.85,1.04),ink,1.2,'--')
    label(5,1.5,'$>2t-2$',size=10);label(5,.58,r'Inside $F\cup D$',ink,9,True)
    label(5,3.03,"$d_H(z,z')>2t$",rust,10)
    label(5,2.49,'Removed pairs',rust)
    save('packing')

def copies():
    start(3.92)
    label(1.59,3.53,'Source',ink,10,True)
    label(8.29,3.53,'Targets',sea,10,True)
    box(.25,.34,2.68,2.82,light)
    label(1.6,2.69,'$X$')
    for y,j in [(2.46,1),(1.03,2)]:
        box(6.83,y-.6,2.93,1.2,pale)
        p=(2.41,y-.45*(3-2*j));q=(7.32,y)
        dot(p);dot(q,sea);arrow((p[0]+.16,p[1]),(q[0]-.17,y))
        label(1.48,p[1],'$(x_'+str(j)+',0)$')
        label(8.51,y,'$(s_'+str(j)+'x_'+str(j)+','+str(j)+')$')
        label(4.83,y+.21*(3-2*j),'$h_{s_'+str(j)+','+str(j)+'}$',sea,11)
    save('copies')

if __name__=='__main__':
    cut();cells();ear();shell();sparse();copies()
