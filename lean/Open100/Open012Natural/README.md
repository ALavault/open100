# OPEN-012 — Descentes naturelles à deux lignes

[Extension de Jacobi](JACOBI.md) — bornes générales, décomptes exacts sur les sept demi-droites et portée des certificats.

## Énoncé et audit

Le fichier `Spec.lean` a été compilé et son empreinte consignée avant la construction des preuves. Il importe les définitions de tableaux et d’ULC du projet. Les trois empreintes de `frozen.sha256` fixent ces sources. L’audit de correspondance ci-dessous est interne, sans relecture humaine indépendante.

* Le diagramme `skew2Row a b c` représente (a+b+c, a+b)/(a). Les lignes de longueurs q=b+c et p=a+b ont b colonnes communes. Quand b=0 les lignes sont disjointes. Un écart horizontal supplémentaire ne change pas les mots possibles. Les paramètres nuls sont admis, même lorsque les deux lignes sont vides.
* Les lignes sont numérotées à partir de zéro, du haut vers le bas. La statistique `rises` compte les indices où le numéro de ligne décroît strictement. La définition utilise les positions des entrées des tableaux standard. `N` somme les monômes correspondants sur tous les tableaux.
* `Formula` correspond à la proposition 2.1, équation (3), de [P. Alexandersson](https://arxiv.org/pdf/2612.34774v1). Dans sa notation les paramètres (a,b,d) valent ici (b+c,a+b,a). Les deux facteurs du terme retranché sont les choix de k−1 parmi a+b+c−1 et de k+1 parmi b+1. À k=0 le terme est nul explicitement. Les cas limites débordant les hypothèses de cette proposition sont prouvés aussi. Voir [Krattenthaler, th. 10.14.1](https://arxiv.org/pdf/1503.05930v3).
* `Target` inclut le calcul du degré et la stricte log-concavité après division des coefficients par les binomiaux du degré effectif. La définition importée `StrictULC` multiplie les deux côtés par les dénominateurs positifs. Pour 1 ≤ k < d elle compare le carré du coefficient central multiplié par k(d−k) au produit des deux voisins multiplié par (k+1)(d−k+1). Le degré vaut min(p,q), sauf pour le rectangle a=c=0 où il vaut b−1, avec soustraction naturelle. Il n’y a aucune condition intérieure en degrés 0 et 1.
* [Alexandersson et Jal, cor. 4.1 et 5.8](https://arxiv.org/pdf/2410.00127v3) fournissent le contexte de l’inégalité large. [Chan et Pak, th. 1.3](https://arxiv.org/pdf/2407.19608v2) permettent une autre approche des cas d’égalité. La preuve Lean est élémentaire et ne postule aucun de ces théorèmes. L’énoncé strict est celui du manuscrit local, pas une citation littérale de ces sources.
* Le contrôle Python indépendant des coefficients par énumération des mots vérifie 112 triplets 0 ≤ a,b,c ≤ 4 de taille totale au plus 12. Il a servi à vérifier les conventions avant la preuve. Lean ne dépend pas de son résultat.

## Dépendances et portée

1. `Open100.Natural012.formula : Formula` utilise la bijection avec les mots du module Open012. Le complément des bits transforme les montées du tableau en transitions comptées par listDes. La séparation par premier symbole et par préfixe donne une récurrence. L’identité de Pascal vérifie la formule fermée.
2. `Open100.Natural012.natural_strict : Target` applique cette formule, le calcul du degré et les inégalités rationnelles. Les cas k=1,2 sont prouvés par développement polynomial dans Lean. Les autres indices utilisent les rapports de binomiaux, la comparaison des accroissements et une inégalité quadratique. Le bord droit et le carré sont traités séparément. `degreeN` est un lemme conditionnel interne. Son hypothèse est satisfaite par `formula` dans le théorème final.
3. `alexandersson89` donne la taille 89, le degré 44, le coefficient linéaire 1239 et l’ULC stricte de N pour (51,44)/(6). La localisation des racines et la minimalité sont hors de cet énoncé.
4. `podoliako_from_SYT` traite les descentes **ordinaires** sur (15,8)/(6). L’identité avec le polynôme réel explicite de Podoliako est prouvée par la formule combinatoire d’Open012 et la rotation. La non-décomposition en facteurs linéaires vient directement de son théorème `SkewDescent.W_not_splits`. Cette branche indépendante ne participe pas à la preuve naturelle.

## Extension certifiée à 89 cases

5. `Turan89.lean` prouve `natural89_not_realRooted` par évaluation entière de la quantité de Turán en −36. Le lemme général `not_realRooted_of_laguerre` relie ce calcul au polynôme sur ℝ. Le théorème `natural89_separation` combine cette obstruction avec l’ULC stricte en degré intrinsèque. Les coefficients sont déduits de `formula` sur les tableaux, sans hypothèse sur une table de valeurs.
6. `Roots89.lean` prouve `natural89_roots`. Les 43 points de dénominateur 1000, de −10000 à 0, donnent 42 changements de signe vérifiés dans le noyau. La factorisation par les racines réelles laisse un quotient de degré au moins deux, car un quotient de degré au plus un contredirait `natural89_not_realRooted`. Il y a donc exactement 42 racines réelles, toutes simples et strictement négatives. Ce résultat porte sur le contre-exemple d’Alexandersson. La minimalité globale reste ouverte.
7. Le contrôle indépendant `check89.py` utilise une récurrence sur les mots et le fichier du dépôt `problems/OPEN-012/natural89/points.txt`. Lean utilise ses propres points explicites et ne lit aucun résultat Python. Les deux modules sont des extensions de la preuve initiale. Les empreintes de `frozen.sha256` restent inchangées.

## Réemploi des sources

Les fichiers Open012.lean et Open012Ext.lean sont identiques octet pour octet aux fichiers de [Lavault v1](https://doi.org/10.5281/zenodo.25475139), archive OPEN-012_lean_manifests.zip. Le complément local Open012ULC.lean fournit notamment les identités sur les produits binomiaux. Les archives arXiv consultées de Krattenthaler, Alexandersson, Alexandersson–Jal et Chan–Pak ne contiennent aucun fichier Lean.

Le fichier Vendor/Podoliako.lean est la copie inchangée de skew-descent-and-tests/lean/SkewDescentCounterexample.lean dans work_package_skew_descent.zip, [Vlad Podoliako v1, 19 décembre 2026](https://doi.org/10.5281/zenodo.25422334). Son en-tête d’origine précise la licence Apache 2.0 et le recours à Claude Opus 5.5. Le texte de la licence figure dans Vendor/LICENSE. Les définitions de tableaux et la jonction dans PodoliakoBridge.lean ne sont pas attribuées à cet article.

## Rejeu

Depuis la racine Lean avec Elan, Lean 4.36.0, Mathlib v4.36.0, Python 3 et les utilitaires GNU, installer le cache Mathlib si nécessaire puis lancer

    lake exe cache get
    bash Open100/Open012Natural/verify.sh

Le script contrôle les empreintes, exécute les petits tests, compile les modules et recherche les listes d’axiomes attendues. Les avertissements de compatibilité du système de modules concernent les fichiers originaux. Les dépendances Mathlib ne sont pas incluses dans le zip.
