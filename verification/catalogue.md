# Cómo se cotejó el catálogo

La selección del 12 de diciembre de 2026 contiene 813 nombres de declaración distintos en 522 archivos de problemas. El ZIP de origen tenía 526 archivos. Su SHA-256 es `7b8ef97b264c3af5f67855223f9eed6f0fe77c4ddb15e296663d88a3e32ddd57`. Los 526 archivos se cotejaron byte a byte antes de ampliar el README. El índice y los 522 Markdown de problemas se han conservado.

## Dos revisiones fijas

- [Formal Conjectures, selección de origen](https://github.com/google-deepmind/formal-conjectures/tree/14eb1c54bf0c1aa233582e763917bfcf506e9803).
- [Formal Conjectures, comparación del 15 de diciembre](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8).
- [Base comunitaria de problemas por número](https://github.com/teorth/erdosproblems/blob/d261e1e8b3fd934ddd9ec91e68effebceeebeb22/data/problems.yaml).

Se comparó la revisión de origen con la final en cuatro tramos para evitar el truncamiento de la lista de archivos. Los tres puntos intermedios fueron los ancestros de primer padre situados a 175, 127 y 80 pasos de la revisión final. Los tramos devolvieron 62, 128, 181 y 97 archivos modificados en el repositorio completo. La unión, restringida a la selección, contiene 75 archivos y 127 declaraciones. Las otras 686 declaraciones pertenecen a los 447 archivos sin cambios.

Para cada fila se verificó la sección correspondiente del Markdown y el identificador de Lean. En los archivos afectados se localizó la declaración, se comparó el texto de su firma ignorando diferencias de espacios y se leyó la categoría. El cotejo cubre las firmas, sin inferir equivalencia semántica entre definiciones ni entre versiones de Mathlib.

| Resultado | Declaraciones |
|---|---:|
| Firma sin cambios en el cotejo | 801 |
| Firma distinta con etiqueta abierta | 10 |
| Firma negada con etiqueta resuelta | 2 |

El primer grupo de cambios afecta a 282, 340, 358, 472, 695, 779 y 897. Los otros dos números son [510](../research/510.md) y [995](../research/995-996.md).

## Cómo interpretar las columnas

En [seguimiento.csv](../seguimiento.csv), `categoria_fc` refleja la revisión fijada. La columna `trabajo` describe el alcance de la nota por declaración. Una fila pendiente puede tener trabajos externos que aún falte estudiar. La columna `pr_de_este_proyecto` puede apuntar a una mejora parcial común a varias filas, como la cota de terminación del 409. Los enlaces a propuestas de otros autores se distinguen en `pr_externa`. Cada propuesta conserva en GitHub su propio estado.

La base comunitaria aporta contexto para los 522 números. Sus campos se incluyen por separado porque el estado general de un número puede diferir del de sus variantes. Por ejemplo, el resultado del 13 con dos sumandos deja pendiente la variante general para un número arbitrario de sumandos.

La búsqueda adicional en GitHub examinó 636 propuestas distintas devueltas por búsquedas de títulos con “Erdős” o “ErdosProblems” entre las PR abiertas. Se cotejaron los nombres locales de las declaraciones, sin el espacio de nombres inicial, con el título y el cuerpo, evitando prefijos seguidos de otro componente de nombre. Se obtuvieron [116 menciones de 99 declaraciones en 100 PR](../research/pr-mentions.csv). Esta muestra puede omitir propuestas y una mención puede señalar expresamente que la pregunta sigue abierta. Los resultados de la búsqueda y la [revisión de Consensus](../research/consensus.md) son fotografías de la fecha de consulta.

## Reproducción del CSV

Con Python 3, PyYAML y Git, ejecutar desde la raíz del proyecto. El script comprueba la huella de la base comunitaria y utiliza la lista fija de archivos afectados por la comparación.

```sh
tmp="$(mktemp -d)"
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git "$tmp/fc"
git -C "$tmp/fc" checkout 91804c04e56b45f7b1a8c398737b9df77a3118d8 -- FormalConjectures/ErdosProblems
curl -fsSL https://raw.githubusercontent.com/teorth/erdosproblems/d261e1e8b3fd934ddd9ec91e68effebceeebeb22/data/problems.yaml -o "$tmp/problems.yaml"
python3 scripts/track.py "$tmp/fc/FormalConjectures/ErdosProblems" "$tmp/problems.yaml"
git diff --exit-code -- seguimiento.csv
```
