from pathlib import Path
import math,json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.lines import Line2D
plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':9})
L=json.loads(Path('proof/d3.json').read_text())
d=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
B={(0,0),(1,0),(0,1)}
W=B|{(a+i,b+j)for a,b in B for i,j in d}
def cells(p):
    g,x,y=p
    return {(x+a,y+b)for a,b in [(0,0),d[g%6],d[(g+1)%6]]}
def xy(p):
    x,y=p
    return x+.5*y,.866025403784439*y
def poly(ax,S,color,mark=False):
    for x,y in S:
        A=[(x+(a+b)/3,y+(c+e)/3)for (a,c),(b,e)in zip(d,d[1:]+d[:1])]
        ax.add_patch(Polygon(list(map(xy,A)),facecolor=color,edgecolor=color,linewidth=.4))
        for i,(a,b) in enumerate(d):
            if (x+a,y+b)not in S:
                z=[xy(A[i-1]),xy(A[i])]
                ax.plot(*zip(*z),color='#1f3444' if mark else '#476075',lw=.58,zorder=3)
def pane(ax,s,subtitle):
    ax.set_aspect('equal');ax.autoscale_view();ax.margins(.03);ax.axis('off')
    ax.set_title(s,size=10,fontweight='bold',color='#143855',pad=8)
    ax.text(.5,-.075,subtitle,transform=ax.transAxes,ha='center',va='top',size=8.5,color='#345063')
fig,axes=plt.subplots(1,3,figsize=(7.1,2.38),gridspec_kw={'width_ratios':[.72,1,1]})
fig.subplots_adjust(left=.01,right=.99,top=.855,bottom=.18,wspace=.16)
for w in W:poly(axes[0],{w},'#5a96aa' if w in B else '#e4eff2')
for w in B:axes[0].plot(*xy(w),'o',ms=3,color='#fff')
pane(axes[0],'A   Allowed support','3 cells inside 12')
for ax,sign in zip(axes[1:],[True,False]):
    M=next(Q for Q in L if any(g>=6 for r in Q for g,x,y in r)==sign)
    for h,r in reversed(list(enumerate(M))):
        for p in r:
            poly(ax,cells(p),'#db8053'if p[0]>=6 else ['#124565','#528fa5','#97c1cc','#e2edf0'][h],True)
    pane(ax,'B   With reflections'if sign else 'C   Rotations only','573 rigid arrangements'if sign else '113 flexible arrangements')
fig.savefig('rings.pdf',metadata={'Creator':'M. Benyovszky','CreationDate':None})
