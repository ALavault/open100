# Extrema de Jacobi pour deux surplombs arbitraires

[Formalisation Lean](../../../lean/Open100/Open012Natural/JACOBI.md) — borne générale, somme minimale 11 et unicité de (5,6) à rotation près, cinq familles à seuil infini, (3,3) à (3,10) et décompte uniforme sur les sept demi-droites. La minimalité des trois grands seuils reste certifiée hors Lean.

Prenons $1\le a\le c$, $b\ge1$, $p=b+a$, $d=c-a$, $q=p+d$.
La rotation permet de placer le plus petit surplomb à gauche.
Le cas droit $a=0$ est traité dans le [manuscrit](../../../submissions/OPEN-012/paper/paper.tex).

**Théorème.** Le polynôme des descentes naturelles $N$ possède au moins
$$
p-2\left\lfloor\frac{a-1}{2}\right\rfloor
$$
racines réelles distinctes strictement négatives. Il y a donc au plus
$\lfloor(a-1)/2\rfloor$ paires conjuguées non réelles, avec multiplicité.
Cette borne est indépendante du grand surplomb et du recouvrement.
La première partie est analytique. La seconde donne un critère plus fin
et des applications assistées par calcul exact.

## 1. Réduction à un polynôme de degré $a-1$

Avec les conventions et les identités de [JACOBI3](JACOBI3.md), posons
$$
n_k=\binom pk\binom{p+d}k-\binom{p-a+1}{k+1}\binom{p+d+a-1}{k-1},
\quad N(t)=\sum_{k=0}^p n_kt^k,\quad L=p(p+d+1).
$$
Les coefficients sont non négatifs par le dénombrement des tableaux.
En décalant le second terme de la somme d'un indice, on a
$$
F=J_p^{0,d},\quad G_j=J_{p-j-1}^{2,d+2j},\quad
H(y)=y^pN((y-1)/y)=F(y)+(1-y)y^aG_a(y).
$$
$F$ a $p$ racines simples intérieures par Rolle appliqué à la formule
de Rodrigues. À ses extrema $u_1<\cdots<u_{p-1}$, son signe est
$(-1)^{p-i}$ et aux extrémités $0,1$ on a $H=F\ne0$.

À un tel extremum $y$, écrivons $v=(1-y)/y$ et
$$
R_j=\frac{y^j(1-y)G_j}{F},\qquad S_j=\frac{y^j(1-y)^2G_j'}{F}.
$$
Ces valeurs se calculent par les polynômes en $v$ suivants.
Comme $F''=(p+d+1)(p+d+2)G_1$, l'équation de Jacobi de $F$
et sa dérivée donnent
$$
R_1=-p/(p+d+2),\qquad S_1=R_1(2-(d+2)v).
$$
Pour $1\le j<a$, posons $h=d+2j+1$,
$\lambda=(p-j-1)(p+d+j+2)$ et $C=(p-j+1)(p+d+j+2)$.
Alors
$$
R_{j+1}=(\lambda R_j+hS_j)/C,\qquad
S_{j+1}=(\lambda+2h)S_j/C-(h+1)vR_{j+1}.
$$
En effet, l'équation de $G_j$ et l'identité de décalage sont
$$
y(1-y)G_j''+[h(1-y)-3y]G_j'+\lambda G_j=0,\qquad
(1-y)G_j''-3G_j'=-CG_{j+1}.
$$
Elles donnent $CyG_{j+1}=\lambda G_j+h(1-y)G_j'$.
En dérivant cette dernière identité avant spécialisation et en éliminant
$G_j''$, on obtient $CyG_{j+1}'=(\lambda+2h)G_j'-(h+1)CG_{j+1}$,
d'où la seconde récurrence.

Ainsi $H/F=Q_a(v)=1+R_a(v)$ aux extrema. Le degré de $R_j$ est $j-1$
et celui de $S_j$ est $j$, leurs signes dominants sont respectivement
$(-1)^j$ et $(-1)^{j+1}$ par récurrence. En $v=0$,
$|R_j(0)|<1$ et $|S_j(0)|<2$ puisque
$\lambda+2h=(p-j+1)(p+d+j)<C$.
Donc $Q_a(0)>0$. Pour $a=1$, $Q_a$ est constant positif.
Sinon, son signe dominant est $(-1)^a$. Ses $a-1$ racines ne peuvent
toutes être positives, car le signe constant serait alors négatif.
Il a au plus $a-2$ racines positives avec multiplicité.

### Comptage, y compris les annulations aux extrema

Entre les $p+1$ nœuds $0,u_1,\ldots,u_{p-1},1$, les signes de $F$
alternent. Si $H$ s'annule à $z$ nœuds, on compte déjà $z$ racines
distinctes et on écarte au plus $2z$ intervalles incidents. Sur chaque
intervalle restant, on gagne une racine intérieure sauf éventuellement
si les signes du quotient aux deux nœuds diffèrent. Chaque différence
consomme une racine positive de $Q_a$ dans un intervalle ouvert disjoint
en $v$, distincte des $z$ racines déjà comptées. Cette règle vaut aussi
à droite car $Q_a(0)>0$. À gauche, le signe du quotient au nœud 0 est
positif alors que celui de $Q_a$ à l'infini peut être négatif, ce qui
coûte au plus un intervalle supplémentaire pour $a$ impair, $a\ge3$.
La perte totale est donc au plus $a-2+\mathbf1_{a\ {\rm impair}}$
pour $a\ge2$, et nulle pour $a=1$. Le changement de variable est
bijectif de $(0,1)$ vers $(-\infty,0)$, ce qui conclut.

## 2. Remplacer les premiers extrema

Fixons $X>0$, $y_T=T/(L+T)$. Supposons que

1. $Q_a(v)>0$ pour $0\le v\le L/X$,
2. au plus $m\le p-1$ extrema de $F$ se trouvent dans $(0,y_X]$,
3. aux points $0<T_1<\cdots<T_s\le X$, le signe de $H(y_{T_i})$
   est $(-1)^{p+i}$, avec $m-s$ pair et non négatif.

Alors les nœuds $0,y_{T_1},\dots,y_{T_s},u_{m+1},\dots,u_{p-1},1$
ont des signes alternés, donnant **au moins $p-m+s$ racines distinctes**.
On peut choisir $m$ majorant sans isoler le moindre extremum.

### Certificats uniformes pour $p\ge P$ entier

[general.py](general.py) vérifie la positivité de chaque polynôme en $p$
de degré au plus $D$ à partir de $D+1$ valeurs. La valeur initiale en $P$
est strictement positive et les différences progressives initiales sont
non négatives à tous les ordres jusqu'à $D$. La formule de Newton conclut.

* Pour le premier test, on multiplie $Q_a(L/(X+z))$ par
  $(X+z)^{a-1}(p+d+2)\prod_{j<a,\,j\ge1} C_j$. Tous les coefficients en
  $z$ sont certifiés positifs. Le dénominateur commun et les numérateurs
  de la récurrence ont degré en $p$ au plus $2a-1$, auquel s'ajoute
  au plus $2(a-1)$ par les puissances de $L$.
* Pour le deuxième test, Descartes appliqué à $F'(y_X-z)$ borne le
  nombre d'extrema à gauche par les variations des signes de
  $F^{(k)}(y_X)/F^{(k)}(0)$, $1\le k\le p$, car le signe de
  $F^{(k)}(0)$ est $(-1)^{p-k}$. Le premier rapport est non nul.
  Par l'équation différentielle dérivée à zéro, chaque rapport est une
  somme alternée de premier terme 1, de raison absolue au rang $j\ge1$
  jusqu'à terminaison
  $$
  \frac{X(p-k-j+1)(p+d+k+j)}{(L+X)j(d+k+j)}
  <\frac X{j(d+k+j)}.
  $$
  Dès $k\ge X-d-1$ le signe est positif. Pour les autres rangs, on
  certifie soit une somme strictement positive jusqu'à 31, soit une
  somme strictement négative jusqu'à 32. Le reste alterné a alors le
  signe favorable car $X<32^2$. La somme jusqu'à $J$ multipliée par
  $(L+X)^J J!(d+k+J)!/(d+k)!$ a degré au plus $2J$.
  Les rangs calculés au-delà de $p$ sont superflus, leur inclusion
  dans la liste prolongée ne peut réduire les variations.
* Pour le dernier test on enlève le facteur de signe $(-1)^p$ et
  l'échelle positive $(1-y_T)^p\binom{p+d}d$ de $H(y_T)$. Il reste
  $\sum_{j=0}^p(-T/L)^j n_{p-j}/\binom{p+d}d$.
  Après troncature à $J=40$ et multiplication par $L^J$, le degré
  est au plus $2J$ par simplification des factorielles. En effet, au
  rang $j$ les deux produits normalisés ont respectivement $j+j$ et
  $(j-a)+(a-1)+(j+1)$ facteurs linéaires, le second étant nul si $j<a$.
  Avant multiplication, la queue en valeur absolue est au plus
  $2d!T^{J+1}/((J+1)!(J+1+d)!)$, puisque le premier produit binomial
  majore $n_{p-j}$, que $p^2<L$ et que $2T\le(J+2)(J+2+d)$.
  On soustrait cette erreur mise à l'échelle du polynôme signé.

## 3. Résultats exacts

Chaque ligne donne $p$ racines simples négatives pour $p<T$ et
**exactement $p-2$ racines simples négatives et une paire non réelle**
pour $p\ge T$. Un seuil infini indique la réalité simple pour tout $b$.

| $(a,c)$ | $T$ | départ $P$ de la coupure | $X$ | $m$ | points $T_i$ |
|---|---:|---:|---:|---:|---|
| (4,4) | $\infty$ | 50 | 15 | 2 | 4,12 |
| (4,5) | $\infty$ | 50 | 20 | 2 | 6,17 |
| (4,6) | $\infty$ | 50 | 28 | 2 | 10,23 |
| (4,7) | $\infty$ | 50 | 36 | 2 | 14,30 |
| (5,5) | $\infty$ | 50 | 32 | 3 | 4,12,24 |
| (5,6) | 268 | 268 | 42 | 3 | 7 |
| (6,6) | 55 | 60 | 50 | 4 | 4,12 |
| (6,7) | 44 | 44 | 68 | 4 | 7,17 |
| (6,8) | 45 | 45 | 83 | 4 | 10,24 |
| (7,7) | 48 | 60 | 88 | 5 | 4,12,24 |
| (3,17) | 805 | borne générale | — | — | — |
| (4,8) | 964 | borne générale | — | — | — |

Pour les seuils finis, il faut aussi exclure la réalité totale.
Pour (5,6), (3,17) et (4,8), [FRONTIERE](FRONTIERE.md) fournit cette
exclusion à partir du seuil et les certificats en dessous. Pour (6,6),
(6,7), (6,8) et (7,7), on applique le même [test](thresholds.py) aux
abscisses respectives 43, 54, 65 et 68 à partir de $P$. Il certifie
$B B''-(B')^2>0$ pour le polynôme renversé et redimensionné
$B(x)=\sum_j n_{p-j}(-x/p^2)^j/\binom{p+d}d$, impossible si toutes
les racines sont réelles par dérivation logarithmique.
Les points du test sont distincts des paramètres de coupure.
Ainsi les deux degrés restants sont entièrement consommés par une
paire conjuguée, d'où aussi la simplicité de toutes les racines.

[general.gp](general.gp) contrôle les 404 cas finis restants sous $P$
par degré, PGCD avec la dérivée et Sturm. Pour reproduire, lancer
ici les deux commandes suivantes.

~~~sh
./general.sh
./frontier.sh
~~~

[general_check.py](general_check.py) ajoute un contrôle indépendant sur
637 triplets ($2\le p\le14$, $0\le d\le6$, $1\le a<p$) à partir des mots
de lignes. Il vérifie la congruence après multiplication par $y^{a-1}$
modulo $F'$ et compte les racines réelles distinctes. Cette grille sert
à détecter les erreurs d'implémentation. La borne universelle vient de
la section 1. La section 2 est un critère suffisant et ne garantit pas
qu'une coupure adéquate existe pour tous les couples.
