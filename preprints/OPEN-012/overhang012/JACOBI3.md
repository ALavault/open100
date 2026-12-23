# OPEN-012 — Frontière exacte pour le surplomb 3

**Proposition.** Pour $a=3$, $3\le c\le16$ et tout recouvrement entier
$b\ge1$, le polynôme des descentes naturelles a uniquement des racines
simples et strictement négatives.

En particulier ceci règle les cinq couples $(3,12)$ à $(3,16)$.
Avec [le seuil du couple (3,17)](FRONTIERE.md), le premier grand surplomb
qui permet un échec lorsque le petit vaut 3 est exactement **17**.
Pour ce couple, le premier échec est à $p=805$, soit $b=802$ et
$2p+14=1624$ cases. Il n'en découle aucune monotonie en $c$.

Cette preuve utilise le calcul exact hors Lean. Pour $3\le c\le10$, [une preuve Lean indépendante](../../../lean/Open100/Open012Natural/JacobiSumBoundary.lean) est aussi disponible. Le contrôle
porte sur quatorze demi-droites entières. Les neuf premières avaient
déjà un [certificat par composition](README.md). La présente preuve
n'utilise aucun décalage auxiliaire de ce certificat.

## 1. Changement de variable et polynôme de comparaison

Posons $p=b+3\ge4$, $d=c-3$, $q=p+d$, $L=p(p+d+1)$.
Le polynôme $N$ de la forme $(q+3,p)/(3)$ vérifie, par la
[formule des tableaux](../../../lean/Open100/Open012Natural/Formula.lean),
$$
 n_k=[t^k]N=\binom pk\binom{p+d}k-\binom{p-2}{k+1}\binom{p+d+2}{k-1}.
$$
Nous prenons les binomiaux nuls hors domaine. Pour $0<y<1$, posons
$H(y)=y^pN((y-1)/y)$ et utilisons les polynômes décalés de Jacobi
$$
 J_n^{\alpha,\beta}(y)=\sum_{i=0}^n
 \binom{n+\alpha}{n-i}\binom{n+\beta}i(y-1)^i y^{n-i}.
$$
Le décalage $i=k-1$ du terme retranché donne
$$
 F=J_p^{0,d},\qquad H=F+(1-y)y^3 J_{p-4}^{2,d+6}.
$$
En particulier $H(1)=F(1)=1$ et $H(0)=F(0)=(-1)^p\binom{p+d}d$.

Par Leibniz, $F$ est la dérivée d'ordre $p$ de $(y-1)^p y^{p+d}$
divisée par $p!y^d$. Par Rolle, la dérivée d'ordre $j\le p$ a au
moins $j$ racines distinctes dans $(0,1)$, outre les multiplicités
$p+d-j$ et $p-j$ aux deux extrémités. Le degré épuise ce décompte.
Donc $F$ a $p$ racines simples intérieures et ses $p-1$ points critiques
$u_1<\dots<u_{p-1}$ s'intercalent strictement.

## 2. Signe aux points critiques

Les identités utilisées ici s'obtiennent en développant les puissances
de $y$ au voisinage de 1 et en appliquant Vandermonde :
$$
 J_n^{\alpha,\beta}(y)=\sum_{i=0}^n
 \binom{n+\alpha}{n-i}\binom{n+\alpha+\beta+i}i(y-1)^i.
$$
En comparant les coefficients on obtient
$$
 (J_n^{\alpha,\beta})'=(n+\alpha+\beta+1)J_{n-1}^{\alpha+1,\beta+1},
 \qquad
 ((1-y)\partial_y^2-(\alpha+1)\partial_y)J_n^{\alpha,\beta}
 =-(n+\alpha)(n+\alpha+\beta+1)J_{n-1}^{\alpha,\beta+2}.
$$
Pour $D=(1-y)\partial_y^2-3\partial_y$, appliquons donc $D$ deux fois à
$F''$. En posant $C=p(p-1)\prod_{j=1}^4(p+d+j)>0$, on a
$$
 C J_{p-4}^{2,d+6}=D^2F''=(1-y)^2F^{(6)}-8(1-y)F^{(5)}+12F^{(4)}.
$$
La même expansion donne
$y(1-y)F''+[d+1-(d+2)y]F'+LF=0$.
À un point critique intérieur, $F\ne0$. Les quotients $U_j=F^{(j)}/F$
sont calculés à ce point en dérivant cette équation $j$ fois :
$$
 U_0=1,\quad U_1=0,\qquad
 y(1-y)U_{j+2}=((d+2+2j)y-d-1-j)U_{j+1}-(p-j)(p+d+1+j)U_j.
$$
En substituant jusqu'à $j=4$ et en posant $t=y/(1-y)$, il vient
$$
 \frac{C y^2}{L(1-y)^2}\frac{H(y)}{F(y)}
 =-(d+2)(d+3)(d+4)(d+5)+3(d+3)(d+4)(L-d-2)t
 +(p-1)(p+d+2)(d^2+dp+7d+6p+12)t^2.
$$
[identity3.py](identity3.py) vérifie cette identité rationnelle symboliquement.

Pour $p\ge50$ choisissons $y_0=X/(L+X)$ avec les valeurs suivantes.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $X$ | 5 | 8 | 11 | 15 | 20 | 25 | 31 | 38 | 45 | 55 | 64 | 73 | 83 | 94 |

À $p=50$, $3X(1-(d+2)/L)>(d+2)(d+5)$ pour chaque colonne.
Le membre gauche croît avec $p$. Ainsi, dès $t\ge X/L$, le terme
linéaire domine en valeur absolue le terme constant. Le terme quadratique
est positif. Les signes de $H$ et $F$ coïncident à tout point critique
de $F$ situé à droite de $y_0$.

## 3. Deux contrôles au point de remplacement

Nous certifions pour $p\ge50$
$$
 (-1)^p H(y_0)<0,\qquad (-1)^{p-k} F^{(k)}(y_0)>0\quad (2\le k\le p).
$$
Le principe de [jacobi3.py](jacobi3.py) est le suivant. Pour un polynôme
$Q(p)$ de degré au plus $m$, il suffit de vérifier $Q(50)>0$ et
$\Delta^i Q(50)\ge0$ pour $1\le i\le m$, par la formule de Newton
$Q(p)=\sum_i\binom{p-50}i\Delta^i Q(50)$. Le script vérifie aussi
$\Delta^{m+1}Q(50)=0$ par redondance.

### Signe de la cible

Après division de $(-1)^p H(y_0)$ par $(1-y_0)^p\binom{p+d}d$, on obtient
$$
 \sum_{j=0}^p \frac{n_{p-j}}{\binom{p+d}d}(-X/L)^j.
$$
Par positivité des coefficients de comptage, la valeur absolue du terme
est majorée par $d!X^j/(j!(j+d)!)$, puisque le premier produit de
binomiaux normalisé vaut $d![p]_j^2/(j!(j+d)!)$, où $[p]_j$ est la
factorielle décroissante. Le rapport des majorants à partir de $j=41$
est inférieur à $1/2$. L'erreur après troncature à 40 est donc au plus
$e=2d!X^{41}/(41!(41+d)!)$.

Le script vérifie la positivité de $L^{40}$ fois l'opposé de la somme
tronquée diminué de $L^{40}e$. C'est un polynôme de degré au plus 80.
En effet, le second produit est nul pour $j<3$ et vaut sinon
$\binom{p-2}{j-3}\binom{p+d+2}{j+d+3}$. Les facteurs $p+1,\ldots,p+d$
se simplifient avec la normalisation, laissant un polynôme de degré $2j$.
La puissance restante $L^{40-j}$ apporte au plus $80-2j$.

### Position par rapport aux extrema

Le développement en zéro de $F$ s'obtient par la formule de Leibniz
ci-dessus en développant $(y-1)^p$. Après dérivation $k$ fois, le signe
en zéro est $(-1)^{p-k}$. Le quotient $F^{(k)}(y_0)/F^{(k)}(0)$ est une
somme alternée commençant par 1 dont le rapport des modules du terme $j$
au précédent est
$$
 \frac{X(p-k-j+1)(p+d+k+j)}{(L+X)j(d+k+j)},\qquad 1\le j\le p-k.
$$
Le produit du numérateur après $X$ vaut $L-(k+j-1)(d+k+j)$.
Le rapport est donc strictement inférieur à $X/[j(d+k+j)]$.
Pour $k\ge X-d-1$ la somme est strictement positive par décroissance
dès le départ. Pour les autres indices, sa troncature au terme impair 31
est une borne inférieure car les termes restants décroissent en module.
Si la série termine plus tôt, le facteur nul au rang $p-k+1$ annule les
termes supplémentaires. On multiplie cette troncature par
$(L+X)^{31}31!\prod_{i=1}^{31}(d+k+i)$, strictement positif. Chaque terme
est de degré au plus 62 en $p$. Le calcul par différences progressives
établit la stricte positivité de ce polynôme pour les indices requis.

Le développement de Taylor de $F''$ en $y_0$ a donc, pour $0\le y\le y_0$,
tous ses termes non nuls du signe $(-1)^p$, avec terme constant non nul.
Ainsi $F'$ a au plus un zéro sur cet intervalle et $u_2>y_0$.

## 4. Décompte

Dans la liste
$$
 0,\ y_0,\ u_2,\ u_3,\ldots,\ u_{p-1},\ 1
$$
les signes de $H$ alternent. En effet, aux extrema retenus le signe est
celui de $F(u_i)$, soit $(-1)^{p-i}$. Les $p$ intervalles ouverts
contiennent donc chacun une racine. Le degré au plus $p$ donne la
simplicité et l'exhaustivité. La transformation $y\mapsto(y-1)/y$
les transporte sur $(-\infty,0)$.

Pour $4\le p<50$, [small3.gp](small3.gp) contrôle directement le degré
et les $p$ racines réelles distinctes par Sturm sur les 644 polynômes.
Les coefficients de comptage et le terme constant 1 excluent les racines
positives ou nulles.

## Rejeu

Exécuter `bash jacobi3.sh` dans ce dossier avec PARI/GP et Python 3.10+.
Le calcul symbolique utilise SymPy via `/usr/bin/python3` ou l’interpréteur
désigné par `PYTHON_SYMPY`. Le reste du contrôle Python est en bibliothèque
standard. [cross3.py](cross3.py) vérifie séparément le changement de
variable et les signes sur un échantillon de tableaux des cinq nouvelles
familles, par récurrence sur les mots de lignes. Pour la frontière à $c=17$,
exécuter aussi `bash frontier.sh`.
