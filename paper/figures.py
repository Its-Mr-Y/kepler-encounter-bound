"""Recreate the two vector figures with Python 3 and ReportLab."""
from math import cos, sin, sqrt
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

R, MU, CAP = 6371., 398600.4418, 9000.
ink, muted, green, gold, grid = '#152C41', '#476173', '#006D68', '#AD5010', '#D5E3E8'
base = Path(__file__).resolve().parent

def distance(t, axis=CAP, miss=1.5):
    # Direct bisection in physical units, independent of the web solver.
    e = 1 - R / axis
    M = abs(t) * sqrt(MU / axis**3)
    lo, hi = 0., 1.
    assert M < hi - e * sin(hi)
    for _ in range(65):
        mid = (lo + hi) / 2
        if mid - e * sin(mid) < M:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    return sqrt((miss * axis * (cos(u) - e) / R)**2 + 4*R*(2*axis-R)*sin(u)**2)

def graph(name, height, heading):
    global c
    c = canvas.Canvas(str(base / (name+'.pdf')), pagesize=(462, height), invariant=1)
    c.setTitle(heading)
    c.setAuthor("Yanni Roguski")
    c.setFillColor(HexColor('#F3F8FA'))
    c.roundRect(0,0,462,height,6,fill=1,stroke=0)
    c.setLineCap(1)
    label(18,height-18,heading,ink,10,'left',True)

def label(x,y,s,col=muted,size=9,align='left',bold=False):
    c.setFillColor(HexColor(col))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[align](x,y,s)

def line(points, col=grid, width=.7, dashed=False):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    c.setDash([3,3] if dashed else [])
    p=c.beginPath()
    p.moveTo(*points[0])
    for point in points[1:]:
        p.lineTo(*point)
    c.drawPath(p)

def dot(x,y,col):
    c.setFillColor(HexColor(col))
    c.circle(x,y,3.2,fill=1,stroke=0)

def times():
    graph('pass',175,'Simultaneous separation  /  km')
    X=lambda s: 45+6.5*s
    Y=lambda v: 29+v*.195
    for v in [0,150,300,450,600]:
        line([(X(0),Y(v)),(X(60),Y(v))],gold if v==450 else grid,.8,v==450)
        label(36,Y(v)-3,str(v),gold if v==450 else muted,9,'right')
    for s in [0,10,20,30,40,50,60]:
        label(X(s),12,str(s)+' s',muted,9,'mid')
    label(X(30),Y(450)+5,'450 km screen',gold,9,'mid',True)
    line([(X(i/20),Y(distance(i/20-30))) for i in range(1201)],green,1.9)
    for t in [0,30,60]:
        dot(X(t),Y(distance(t-30)),green)
    for t in [0,60]:
        label(X(t)+(7 if not t else -7),Y(distance(30))+2,'539.3461',green,9,'left' if not t else 'right',True)
    label(X(30),Y(1.5)+19,'1.5 km',green,9,'mid',True)
    c.save()

def offset():
    graph('timing',154,'Reading at each sample  /  km')
    X=lambda t: 47+t*6.4
    Y=lambda d: 27+d*.083
    for v in [0,500,1000]:
        line([(X(0),Y(v)),(X(60),Y(v))])
        label(38,Y(v)-3,str(v),muted,9,'right')
    for t in [0,15,30,45,60]:
        label(X(t),11,str(t)+' s',muted,9,'mid')
    for col,dt in [(gold,lambda t:60-t),(green,lambda t:t)]:
        line([(X(i/4),Y(distance(dt(i/4)))) for i in range(241)],col,1.05,True)
    line([(X(i/4),Y(distance(min(i/4,60-i/4)))) for i in range(241)],ink,2.35)
    label(X(0)+6,Y(distance(60))-1,'Last',gold,9,'left',True)
    label(X(60)-6,Y(distance(60))-1,'First',green,9,'right',True)
    dot(X(30),Y(distance(30)),ink)
    label(X(30),Y(distance(30))+18,'Maximum',ink,9,'mid',True)
    label(X(30),40,'Smaller reading',ink,9,'mid',True)
    c.save()

if __name__ == '__main__':
    assert 539.346101650 < distance(30) < 539.346101651
    times()
    offset()

