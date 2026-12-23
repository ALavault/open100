# OPEN-012 — Ce que Lean vérifie pour les extrema de Jacobi

Le point d'entrée maître est `Open100.Open012Natural.JacobiFinal`, une façade
racine concise ré-exportant l'architecture modulaire **ProofLens V6** en deux
couches :

### Architecture ProofLens V6 (`Jacobi/` + `Certs/`)

| Couche | Module | Rôle | Contenu principal |
|---|---|---|---|
| Façade | [JacobiFinal.lean](JacobiFinal.lean) | Point d'entrée | Importe `Jacobi.Rays` et `Jacobi.Boundary`, vérifie les axiomes des théorèmes titres |
| `Jacobi/` | [FiniteGrid.lean](Jacobi/FiniteGrid.lean) | `PLUMBING` | Grilles finies exactes (`exactGrid`, `exact_grid`), forward differences de Newton (`jacobi_newton`), prédicats de gaps (`gap_sign`) |
| `Jacobi/` | [GraeffeKurtz.lean](Jacobi/GraeffeKurtz.lean) | `PILLAR` | Certificat noyau **Graeffe–Kurtz** en récursion structurelle pure (`graeffe_kurtz_realCount`, `graeffe_kurtz_range`, `gkRange`, `gkCheck`) |
| `Jacobi/` | [Extrema.lean](Jacobi/Extrema.lean) | `PILLAR` | Polynômes de Jacobi `jb`/`jr`, récurrence, chaînes d'extrema, comparaison, partition complexe `realCount`/`nonrealCount`, bornes générales |
| `Jacobi/` | [Straight.lean](Jacobi/Straight.lean) | `REDUCTION` | Lien et réalité des racines pour les formes droites ($a = 0$) |
| `Jacobi/` | [LaguerreTail.lean](Jacobi/LaguerreTail.lean) | `PILLAR` | Renversement, jets, symétrie, majorants, oracle de queue de Laguerre, témoins de persistance (`persistent_not_real`, `tailTest`, `gap_*`, `jacobi_*_p*`) |
| `Jacobi/` | [CutCriterion.lean](Jacobi/CutCriterion.lean) | `PILLAR` | Critère de coupure, Descartes, variation, **cône unifié** (`p ≥ 44`, `d ≤ 13`, `0 < X ≤ 100` avec `46 ≤ p ∨ X ≤ 96` — élimine `JacobiCone96`), transfert, homotopie, assemblage (`cut_roots`, `use_cut`, `full_cut`) |
| `Jacobi/` | [Rays.lean](Jacobi/Rays.lean) | `REDUCTION` | Décomptes exacts et seuils sur les 7 rayons critiques dont `(5,6)` à $p=268$ (`natural_seven_exact`, `natural_seven_cases`, `natural_seven_persist`, `natural_four_thresholds`, `natural_five_thresholds`, `threshold_5_6`, `first_*`, `finite_5_6`, `grid_267`, `grid_268`, `natural_ray_bounds`) |
| `Jacobi/` | [Boundary.lean](Jacobi/Boundary.lean) | `REDUCTION` | Classification complète $a+c \le 11$ et frontière exacte en $a=3$ (`natural_straight`, `natural_sum_le_10`, `natural_sum_le_11_except_56`, `natural_classification_sum_le_11`, `natural_three_exact_boundary`, `natural_a3_real_le_16`, `natural_a3_boundary`) |
| `Certs/Cones/` | `Strip3Low`, `Box`, `Rays`, `Cert38`..`Cert313` | Certificats | Certificats de cônes isolés (légers regroupés ; lourds `Cert38`..`Cert313` séparés pour compilation parallèle) |
| `Certs/Graeffe/` | `Low`, `Strip3Lo`, `Strip3MidA`/`B`, `Strip3_16a`..`c`, `Ray56_0`..`15` | Certificats | 23 certificats noyau **Graeffe–Kurtz** (756 lignes au total, découpés par `p` pour faible empreinte RAM), remplaçant toutes les grilles rationnelles à racines réelles |
| `Certs/Grids/` | `SevenSeven` | Certificats | Unique grille résiduelle non réelle pour `(7,7; 48 ≤ p < 60)` (12 lignes, 87 lignes Lean) |

Les énoncés portent sur le polynôme `N` de la définition gelée dans
[Spec.lean](Spec.lean), avec les descentes naturelles et les formes
`skew2Row a b c`. Le coefficient combinatoire est obtenu par `formula`.
Aucune hypothèse de formule, de réalité des zéros de Jacobi ou d'entrelacement
ne figure dans les deux bornes générales.

## Bornes sans condition supplémentaire

Pour $a,b,c>0$, posons $r=\min(a,c)$ et $p=r+b$.

* `natural_negative_roots` construit un ensemble d'au moins
  $p-2\lfloor(r-1)/2\rfloor$ racines réelles distinctes strictement négatives.
* `natural_nonreal_roots` borne par $2\lfloor(r-1)/2\rfloor$ le cardinal
  du multiensemble des racines complexes de partie imaginaire non nulle.
* `natural_small_overhang` donne le décompte complet pour $r\le2$.
  `natural_one_pair` montre que pour $r\le4$, tout échec de la réalité
  totale coûte exactement deux degrés. La condition d'échec est explicite.

Ces théorèmes sont dans [Jacobi/Extrema.lean](Jacobi/Extrema.lean). La preuve travaille dans
la variable originale $x<0$. Elle utilise la suite de polynômes
$$
B_i(x)=\sum_k\binom p{k+i}\binom qk x^k,\qquad q=p+|c-a|.
$$
La section *Chain* construit les nœuds par récurrence descendante
avec la relation contiguë (*Recurrence*). Le théorème des valeurs
intermédiaires fournit les racines, puis le degré exclut toute racine
supplémentaire entre elles. Aux zéros de $B_1$, les sections *Eval* et *Link*
donnent l'identité de comparaison avec $B_0$. Le paramètre d'indice de `jr`
vaut $r-1$. *Count* traite également les zéros aux nœuds. *Budget* réserve une
racine positive au multiplicateur non constant. *Complex* prouve la partition
du degré par passage de ℝ à ℂ avec les multiplicités.

## Décomptes exacts et portée

`realCount a b c l` signifie que les racines réelles comptées avec
multiplicité et les racines réelles distinctes ont toutes deux cardinal
$l$, et que chacune est strictement négative. `natural_seven_cases`
associe à chaque triplet de `jacobiCases` le décompte $p-2$ et exactement
deux racines non réelles. [Jacobi/Rays.lean](Jacobi/Rays.lean) distingue le
constat au point donné de la minimalité de ce point.

| Surplombs | $p$ | Décompte réel au point | Autres longueurs contrôlées ici |
|---|---:|---:|---|
| (3,17) | 805 | 803 | borne générale |
| (4,8) | 964 | 962 | borne générale |
| (5,6) | 268 | 266 | 6 à 267 (minimalité prouvée dans Lean : `first_5_6`, `threshold_5_6`) |
| (6,6) | 55 | 53 | 7 à 59 |
| (6,7) | 44 | 42 | 7 à 43 |
| (6,8) | 45 | 43 | 7 à 44 |
| (7,7) | 48 | 46 | 8 à 59 |

Les cinq dernières lignes ont chacune un théorème `first_*` prouvant la
minimalité sur tous les recouvrements positifs (`natural_five_thresholds` dans
[Jacobi/Rays.lean](Jacobi/Rays.lean), combinant `threshold_5_6` et `natural_four_thresholds`).
Pour `(5,6)`, les 262 longueurs `6 ≤ p ≤ 267` sont certifiées dans le noyau par
les 16 modules parallèles `Certs/Graeffe/Ray56_0` à `Ray56_15` (`graeffe_kurtz_range` /
`graeffe_kurtz_realCount`, `k ≤ 6`), ce qui donne `finite_5_6`, `grid_267` et `first_5_6`
(tandis que `grid_268` découle directement de `persist_exact_5_6 268 le_rfl`, et
`natural_seven_cases` est un corollaire d'une ligne de `natural_seven_exact`).
Les familles `(4,4..7)`, `(5,5)`, `(6,6..8)` et `(7,7)` jusqu'au seuil sont certifiées
dans `Certs/Graeffe/Low.lean` (`k = 4`), et l'unique grille rationnelle résiduelle
(non réelle) `Certs/Grids/SevenSeven.lean` couvre `(7,7; 48 ≤ p < 60)`.
Aucun témoin rationnel n'est nécessaire pour les polynômes à racines toutes réelles ;
les certificats Graeffe–Kurtz sont vérifiés intégralement par `decide +kernel` sans axiome.

## Persistance sur les demi-droites entières

[Jacobi/Rays.lean](Jacobi/Rays.lean) contient trois énoncés uniformes.

* `natural_seven_persist` exclut la réalité totale pour **chaque entier**
  $p\ge t$ des sept lignes. La borne inférieure sur le nombre de racines
  non réelles, avec multiplicité, est 2 dans les deux orientations
  (`natural_ray_bounds`).
* `natural_four_thresholds` donne l'équivalence entre réalité totale et
  $a+b<t$ pour (6,6), (6,7), (6,8) et (7,7), avec $b>0$. Elle utilise
  les décomptes finis sous le seuil et la persistance au-delà.
* `persist_exact_3_17` et `persist_exact_4_8` donnent $p-2$ racines réelles
  simples strictement négatives pour tout $p\ge805$ et $p\ge964$ respectivement.
  En effet, la borne générale pour $a\le4$ limite la perte à deux degrés.

### Certificat de Laguerre uniforme

On pose $P=N$ dans ℝ[X], $q=p+d$, $A=\binom{p+d}d$, $y=x/m>0$.
Si $P$ se scinde sur ℝ, son polynôme renversé $R$ se scinde également
([Jacobi/LaguerreTail.lean](Jacobi/LaguerreTail.lean)). Par l'inégalité de Laguerre en $-y/p^2$,
les trois valeurs $D_k=R^{(k)}(-y/p^2)/p^{2k}$ doivent satisfaire
$D_1^2\ge D_0D_2$.

[Jacobi/LaguerreTail.lean](Jacobi/LaguerreTail.lean) développe les $D_k$ en sommes finies, majore
le coefficient d'indice $j$ du renversé par $A p^{2j}/(j!)^2$, et borne chaque reste
pour $k=0,1,2$ par $A/E$ dès que les deux tests entiers de `tailTest` garantissent un
rapport au plus $1/2$ et un premier terme au plus $A/(2E)$.

Soient $L=p^{2J}m^J$, $B=AL$ et $v,w,u$ les trois sommes tronquées
multipliées par $L$. [Jacobi/LaguerreTail.lean](Jacobi/LaguerreTail.lean) les identifie aux entiers
calculés par l'oracle noyau. La positivité de
$$
E(vu-w^2)-(v^2+2w^2+u^2+6B^2)
$$
entraîne $D_1^2<D_0D_2$ même après les trois erreurs de troncature
([Jacobi/LaguerreTail.lean](Jacobi/LaguerreTail.lean), [Jacobi/Rays.lean](Jacobi/Rays.lean)).
Le terme de sécurité vient de la majoration de chaque produit linéaire
par une somme de carrés et des deux erreurs quadratiques par $B^2/E$ chacune.

[Jacobi/LaguerreTail.lean](Jacobi/LaguerreTail.lean) construit ce polynôme en $p$ par factorielles
décroissantes et prouve la borne de degré $4J+2d$. Les différences
progressives initiales sont contrôlées dans le noyau par `Certs/Gaps/GapsZ.lean` et reliées
à la formule de Newton, ce qui propage la stricte positivité à tout $p\ge s$.
Le générateur externe de paramètres ne fait pas partie de la preuve.

| $(a,c)$ | $t$ | $s$ | $x/m$ | $J$ | $E$ |
|---|---:|---:|---:|---:|---:|
| (3,17) | 805 | 805 | 103853/1000 | 40 | 11875364459488592 |
| (4,8) | 964 | 964 | 37873/1000 | 27 | 297865242407049 |
| (5,6) | 268 | 268 | 32261/1000 | 22 | 6673733842 |
| (6,6) | 55 | 55 | 43 | 22 | 8998795 |
| (6,7) | 44 | 44 | 54 | 25 | 73785377 |
| (6,8) | 45 | 45 | 65 | 29 | 14417483229 |
| (7,7) | 48 | 60 | 68 | 25 | 184067 |

Pour (7,7), le théorème `finite_7_7` fournit le raccord de 48 à 59 inclus.

### Décompte uniforme exact

Dans [Jacobi/Rays.lean](Jacobi/Rays.lean), `natural_seven_exact` démontre que
pour chaque triplet $(a,c,t)$ du tableau et chaque entier $p\ge t$,
$N(a,p-a,c)$ a exactement $p-2$ racines réelles simples strictement
négatives et deux racines non réelles comptées avec multiplicité.

Pour les cinq dernières lignes, la coupure est $-p^2/X$. Les échantillons
sont les points $-p^2/w$ dans l'ordre indiqué. Le nombre $m$ majore le
nombre d'extrema à gauche de la coupure, celle-ci comprise.

| $(a,c)$ | Début de la coupure | $X$ | $w$ | $m$ |
|---|---:|---:|---|---:|
| (5,6) | 268 | 40 | 7 | 3 |
| (6,6) | 55 | 50 | 4, 12 | 4 |
| (6,7) | 44 | 68 | 7, 17 | 4 |
| (6,8) | 45 | 80 | 10, 24 | 4 |
| (7,7) | 60 | 88 | 4, 12, 24 | 5 |

[Jacobi/CutCriterion.lean](Jacobi/CutCriterion.lean) regroupe le cône unifié (signes à partir de l'indice 26, contrôlés aux bords par `Certs/Cones/Cert*.lean`), la transmission des signes à la suite effective et la borne sur le nombre d'extrema par variations, la positivité du facteur de comparaison à droite de la coupure, le contrôle des signes aux échantillons avec borne de reste, et l'assemblage (`use_cut` / `full_cut`) avec $m-2$ échantillons et la non-réalité persistante ([Jacobi/Rays.lean](Jacobi/Rays.lean)).
Pour (7,7), `Certs/Grids/SevenSeven.lean` (`finite_7_7_nonreal`) couvre les entiers de 48 à 59.

## Frontière en fonction de la somme des surplombs et tranche $a = 3$

[Jacobi/Boundary.lean](Jacobi/Boundary.lean) (ré-exporté par [JacobiFinal.lean](JacobiFinal.lean)) prouve, pour tout recouvrement $b>0$ :

* `natural_sum_le_10` et `natural_counterexample_bounds` : tout contre-exemple
  vérifie $a \ge 3$, $c \ge 3$ et $a + c \ge 11$ (`natural_sum_bound`).
* `natural_sum_eleven` et `natural_classification_sum_le_11` : **classification
  complète et inconditionnelle en Lean 4** pour toute somme $a + c \le 11$ et
  tout $b > 0$ :
  $$\mathrm{RealRooted}(N(\mathrm{skew2Row}\ a\ b\ c)) \iff \bigl(\neg((a=5 \land c=6) \lor (a=6 \land c=5)) \lor b < 263\bigr).$$
* `natural_five_thresholds` : équivalence exacte $\mathrm{RealRooted}(N(a,b,c)) \iff a+b < t$
  pour les cinq rayons $(5,6,268)$, $(6,6,55)$, $(6,7,44)$, $(6,8,45)$ et $(7,7,48)$.
* `natural_three_exact_boundary`, `natural_a3_real_le_16` et `natural_a3_boundary` :
  **classification complète en Lean 4** de la tranche $a = 3$, $0 \le c \le 17$ :
  réalité totale pour tout $c \le 16$ et tout $b > 0$, et premier échec à $c = 17$
  (témoin $b = 802, p = 805$, puis exactement $p - 2$ racines réelles simples et
  deux non réelles pour tout $p \ge 805$ via `persist_exact_3_17`).

[Jacobi/Boundary.lean](Jacobi/Boundary.lean) exclut tout le carré
$\{3,4,5\}^2$ (`natural_box`). Les théorèmes `natural_five_full`, `natural_three_full`
et `natural_three_exact_boundary` donnent $p$ racines négatives simples pour tout
$p>a$ dans les familles ci-dessous. Dès $p=50$ (ou $p \ge s$ pour $c = 11..16$),
la section *Three Boundary* emploie la coupure $-p^2/X$ et autant de points $-p^2/w$
que d'extrema écartés au maximum, avec le cône unifié (`p ≥ 44`, `d ≤ 13`, `0 < X ≤ 100`, `p ≥ 46 ∨ X ≤ 96`)
dans [Jacobi/CutCriterion.lean](Jacobi/CutCriterion.lean).
`full_cut` applique le critère sans perte de degré.

| $(a,c)$ | Début de coupure $s$ | $X$ | $w$ |
|---|---:|---:|---|
| (4,4) | 50 | 15 | 4,12 |
| (4,5) | 50 | 20 | 6,17 |
| (4,6) | 50 | 28 | 10,23 |
| (4,7) | 50 | 35 | 14,30 |
| (5,5) | 50 | 32 | 4,12,24 |
| (3,3) à (3,10), dans l'ordre | 50 | 5,8,12,16,21,26,32,38 | 3,5,8,12,17,22,28,34 |
| (3,11) à (3,16), dans l'ordre | 55,70,80,90,110,145 | 45,53,61,70,80,100 | 41,50,59,69,80,93 |

Pour les longueurs sous le début de coupure, `Certs/Graeffe/Strip3Lo`,
`Strip3MidA`/`Strip3MidB` et `Strip3_16a`..`Strip3_16c` certifient toute la bande
`(3,3..16)` dans le noyau par Graeffe–Kurtz (`k = 4` pour `c ≤ 11`, `k = 5` pour
`c = 12..15` et `p ≤ 138` à `c = 16`, `k = 6` uniquement pour `139 ≤ p ≤ 144` à `c = 16`).

## Ce qui reste hors Lean

Seule la minimalité des **deux** plus grands seuils — `(3,17)` sous $p = 805$
(801 cas) et `(4,8)` sous $p = 964$ (959 cas) — reste vérifiée hors Lean par
certificats GMP exacts dans
[overhang012/frontier.sh](../../../problems/OPEN-012/overhang012/frontier.sh).
(Les scripts indépendants `jacobi3.sh`, `general.sh` et `reproduce.sh` fournissent
des contrôles redondants.)

Pour rejouer depuis la racine Lean, lancer
`bash Open100/Open012Natural/verify.sh`. Le script vérifie les empreintes
(`frozen.sha256` et `sources.sha256`), exécute `check.py` et `check89.py`,
compile `Open012Natural`, `PodoliakoBridge` et `JacobiFinal`, et contrôle les
listes d'axiomes (`[propext, Classical.choice, Quot.sound]`). Les définitions
gelées restent inchangées.
