# OPEN-012 — Seuils des descentes naturelles à deux lignes

On garde les conventions et la formule des coefficients du [premier certificat](README.md).
Après rotation, $a\le c$, $b\ge1$, $p=b+a$, $d=c-a$, $q=p+d$.
La forme est $(q+a,p)/(a)$ de taille $2p+d$. Écrivons $N(t)=\sum n_k t^k$.

## Résultat assisté par calcul exact

Dans chacune des trois premières lignes, **toutes les racines sont réelles
si et seulement si $p<T$**. Avant le seuil, elles sont simples et négatives.
Dans la dernière ligne, elles sont toutes réelles négatives pour tout $p\ge5$.

| $(a,c)$ | $d$ | $T$ | premier $b$ en échec | première taille en échec | $X$ |
|---|---:|---:|---:|---:|---:|
| (5,6) | 1 | 268 | 263 | 537 | 32,261 |
| (4,8) | 4 | 964 | 960 | 1932 | 37,873 |
| (3,17) | 14 | 805 | 802 | 1624 | 103,853 |
| (4,7) | 3 | aucun | — | — | — |

Avec les cas $a\le2$ du manuscrit local, dont sa proposition sur $a=2$,
et les treize familles du premier certificat, il s'ensuit que le minimum
de $a+c$ parmi les contre-exemples connexes à deux lignes vaut **11**.
À somme 11, les possibilités restantes avec $a\ge3$ sont (3,8), (4,7)
et (5,6). Les deux premières ont toutes leurs racines réelles. Ainsi,
à rotation près, les seuls échecs de somme 11 sont les $(5,6)$ avec $b\ge263$.
Le premier est $(274,268)/(5)$. Le minimum de $\min(a,c)$ parmi tous
les échecs vaut **3**, grâce à $(3,17)$. Le premier $c$ permettant un échec
pour $a=4$ vaut **8**, et pour $a=5$ il vaut **6** sous la convention $a\le c$.
Pour $a=3$, [la preuve par les extrema de Jacobi](JACOBI3.md) fixe le premier $c$ à 17.
Ces minima de surplomb ne sont pas des minima globaux en nombre de cases.

Les scripts antérieurs [bounds.py](../natural89/bounds.py) et
[finite.py](../natural89/finite.py) contenaient déjà les couples (5,6)
et (4,8) et les témoins 32 et 38. Les certificats ici portent sur les seuils
exacts. Le contrôle n'est pas formalisé dans Lean. Aucune priorité
bibliographique n'est revendiquée.

## En dessous des seuils

Pour chaque $a+1\le p<T$, [brackets.cpp](brackets.cpp) exige exactement
$p-1$ entiers positifs strictement croissants $z_i$ et vérifie par Horner
entier le signe $(-1)^i$ de $2^{28p}N(-z_i/2^{28})$, pour $1\le i<p$.
Les coefficients constant et dominant sont strictement positifs. Les signes
à zéro et vers moins l'infini complètent donc $p$ intervalles ouverts disjoints
contenant chacun au moins une racine. Le degré les rend simples et exhaustives.
Les 2 022 lignes sont obligatoires, soit 821 501 points intérieurs.
[suggest.cpp](suggest.cpp) propose ces points en virgule flottante via une
récurrence de Jacobi. Une erreur de cette heuristique fait échouer le contrôle.

## À partir des seuils

Posons $C=\binom{p+d}d$ et
$$
 F_p(x)=\frac1C\sum_{j=0}^p n_{p-j}(-x/p^2)^j,\qquad
 n_{p-j}=\binom pj\binom{p+d}{j+d}
 -\binom{p-a+1}{j-a}\binom{p+d+a-1}{j+d+a}.
$$
Le second produit vaut zéro pour $j<a$. Ce renversement suivi d'une
homothétie conserve la réalité de toutes les racines car $N(0)=1$.
Si $F_p$ est à racines réelles, alors $F_p'^2-F_p F_p''\ge0$ sur la droite
réelle par dérivation logarithmique et continuité.

Fixons $J=40$ et les rationnels $X$ du tableau. Pour $k=0,1,2$,
$U_k(p)$ est $p^{2J}$ fois la dérivée d'ordre $k$ en $X$ de la somme tronquée
à $j\le J$. Chacun est un polynôme en $p$ de degré au plus $2J$.
En effet, le premier produit divisé par $C$ est
$d![p]_j^2/(j!(j+d)!)$, avec $[p]_j$ la factorielle décroissante.
Dans le second produit, $[p+d+a-1]_{j+d+a}$ contient les $d$ facteurs
$(p+1)\cdots(p+d)$ du dénominateur, laissant après simplification un produit
de degré total $2j$. La puissance $p^{2J-2j}$ conclut.

Par positivité des coefficients et majoration par le premier produit,
le terme absolu de rang $j$ après dérivation est au plus
$d!X^{j-k}/((j-k)!(j+d)!)$. Le rapport des majorants à partir du premier
terme omis est au plus $1/2$ car $2X\le J(J+2+d)$. L'erreur est donc au plus
$$
 e_k=\frac{2d!X^{J+1-k}}{(J+1-k)!(J+1+d)!}.
$$
[thresholds.py](thresholds.py) vérifie la positivité de $p^{2J}\pm U_k$ et de
$$
 U_0U_2-U_1^2-(2e_1+e_1^2+e_0+e_2+e_0e_2)p^{4J}.
$$
La vérification porte sur la valeur initiale strictement positive et toutes
les différences progressives non négatives jusqu'à l'ordre $4J$ en $T$.
Par la formule de Newton, ces inégalités valent pour tout entier $p\ge T$.
Le premier groupe borne en valeur absolue les trois dérivées tronquées par 1.
Le second donne alors $F_p'(X)^2-F_p(X)F_p''(X)<0$ même après les erreurs.
[boundary.gp](boundary.gp) contrôle en outre directement la violation pour
$N$ en $-T^2/X$ aux trois seuils, sans troncature.

## Le cas (4,7)

On applique la preuve de composition du [premier certificat](README.md)
avec $r=120$, $m=a+r=124$, $n=m+1=125$. On utilise $Z_p(x)=H_p(1+x)$.
Pour $5\le p<200$, [finite47.gp](finite47.gp) vérifie directement $N$ par Sturm.
Pour $200\le p<400$ il vérifie les 125 racines réelles distinctes de $Z_p$.

Voici la justification de la formule rapide employée par GP. Posons
$V(j)=M(p-j)$. En développant par Newton dans l'indice renversé,
$$
 Z_p(x)=\sum_{i=0}^n(-1)^i\binom pi\Delta^i V(0)x^i .
$$
En effet, $H_p(u)=\sum_k\binom pk M(k)u^k(1-u)^{p-k}$.
Dans $V(j)$, les deux expressions non linéaires en $j$ sont
$[d+m+j]_m$ et $[j]_a[d+m+j]_r$.
Leurs coefficients dans la base $[j]_i$ sont respectivement
$$
 A_i=\binom mi[d+m]_{m-i},\qquad
 B_i=\binom r{i-a}[d+m+a]_{m-i},
$$
par Vandermonde, en développant le second produit en $j-a$ avant multiplication
par $[j]_a$. On prend zéro hors des indices admissibles. Comme
$j[j]_i=[j]_{i+1}+i[j]_i$, le coefficient de $x^i$ dans $Z_p$ vaut
$$
 (-1)^i[p]_i\left(
 ((p+1-i)A_i-A_{i-1})[p]_{a-1}
 -((p-i)B_i-B_{i-1})[p+d+a-1]_{a-1}\right).
$$

Pour $p\ge400$, [tail47.py](tail47.py) utilise directement les différences
de $V$. Le coefficient de $x^i$ a degré au plus $i+a$ en $p$. Le certificat
vérifie un coefficient dominant négatif, $Z_p(-5/4)<0$, $Z_p(0)>0$ et
122 signes alternés en $x_i=v_i/(10^7p+s_i)$, à partir du signe négatif.
Les couples entiers sont dans [grid47.txt](grid47.txt). Les dénominateurs sont
positifs et l'ordre des points découle de celui à 400 et de la croissance des
$v_i$, après multiplication croisée. Après multiplication par le dénominateur
à la puissance $n$, chaque expression à contrôler a degré au plus $n+a=129$.
Les différences progressives à 400 suffisent comme précédemment.
Les signes aux deux infinis ajoutent les intervalles extrêmes. On obtient deux
racines négatives et 123 positives pour $Z_p$. La composition conclut pour $N$.

## Rejeu

Depuis ce dossier, avec Python 3.10+, g++ C++17, OpenMP, GMP et PARI/GP,
exécuter `bash frontier.sh`. Le script n'utilise aucun service externe.
Pour les 13 familles antérieures, exécuter séparément `bash reproduce.sh`.
