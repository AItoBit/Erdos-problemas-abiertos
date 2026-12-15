# Cuarta ronda de revisión con Lema

**15 de diciembre de 2026** · [Seguimiento](../seguimiento.csv) · [Resultados Lean](resultados.csv) · [Declaraciones de esta ronda](../research/round4.json)

## Alcance del cotejo

Se recuperaron las 813 entradas de Lema en 82 páginas, cubriendo los 522 números de la selección original. Cada nombre, firma Lean y URL de origen coincidió con el [índice](../indice.csv) y los [enunciados](../enunciados). Con la versión local del motor de Lema se ejecutó `preparar_investigacion` para cada pareja de número y firma, usando la firma como `enunciado`. El [índice de huellas](lema-index.csv) conserva el SHA-256 del texto UTF-8 del bloque Lean original sin espacios exteriores y las áreas sugeridas. Son orientaciones automáticas que pueden equivocarse. La verificación de huellas se repite sin acceder al plugin.

El [cotejo con la revisión de Formal Conjectures del día 15](catalogue.md) es distinto. Hay doce cambios textuales de firma entre las dos revisiones de ese repositorio. La comparación con Lema toma como referencia la selección de origen. Las fichas por número pueden asignar a un problema un estado que no se aplica a todas sus variantes.

Se añadieron 50 estudios individuales en 29 números. En [el mapa de la ronda](../research/round4.json) cada clave es un nombre de declaración. Sus campos son el resultado resumido, el nombre de la nota, la PR propia y la PR de terceros, con valores nulos si no hay enlace. El seguimiento integra este mapa con el de las rondas anteriores.

## Qué se comprobó en Lean 4.34.1

| Alcance | Evidencia |
|---|---|
| 110 resultados en 23 módulos del proyecto principal. Seis nuevos resultados en los problemas 263, 276 y 288. | [Ejecución](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49509604033) · [Dependencias](lean.txt) |
| La refutación de la racionalidad universal del 269. Se verificó la huella del archivo de timlantin y se conservó su prueba de la irracionalidad para los primos 2 y 3. | [Fuente](https://github.com/lefttosolve2/open-math-agents/blob/f4f5b06e4fb237797ebfc55c52e8dd64e40471da/proofs/Erdos269.erdos_269.variants.rational.lean) · [Adaptación](../bridges/269) · [Registro](lean269.txt) |
| Las respuestas de Ilia Pauzner para Graham en el 282 y para todo N en el 308. | [Fuente del 282](https://github.com/ilpauzner/formal-conjectures/blob/9f462120f7a12b6ebd0286a53bdbde1d7b4e3781/FormalConjectures/ErdosProblems/282.lean) · [Fuente del 308](https://github.com/ilpauzner/formal-conjectures/blob/aae19076afe4b8272ee9ad67ffa068c55c91943f/FormalConjectures/ErdosProblems/308.lean) · [Registro del 282](lean282.txt) · [Registro del 308](lean308.txt) |
| Las tres declaraciones nuevas en los módulos exactos enviados a Formal Conjectures, partiendo de la revisión `91804c04`. Sus copias del proyecto principal ya cuentan entre los 110 resultados. | [Parches](../bridges/lema) · [Ejecución](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49509712618) · [Dependencias](lema-fc.txt) |

Las pruebas externas se recompilaron con las definiciones pertinentes y se aplicaron a los enunciados del índice. Las [instrucciones del 269](../.github/workflows/reproduce269.yml) y las [del 282 y el 308](../.github/workflows/reproduce-unit.yml) fijan las revisiones públicas. Se puede inspeccionar qué se extrae en [extract269.py](../scripts/extract269.py) y [extract_unit.py](../scripts/extract_unit.py). Las tres adaptaciones dependen únicamente de `propext`, `Classical.choice` y `Quot.sound`. Los lemas enviados a Formal Conjectures tienen las mismas dependencias. Se conservan las preguntas todavía abiertas con los marcadores previos del catálogo. Ninguno de esos marcadores interviene en las demostraciones nuevas.

Se enviaron dos PR propias en inglés, [10587](https://github.com/google-deepmind/formal-conjectures/pull/10587) y [10588](https://github.com/google-deepmind/formal-conjectures/pull/10588). Ambas pasaron la compilación de destino, [276](https://github.com/google-deepmind/formal-conjectures/actions/runs/49511497613) y [288](https://github.com/google-deepmind/formal-conjectures/actions/runs/49511504294). Para las tres reproducciones ya había propuestas de terceros, [8501](https://github.com/google-deepmind/formal-conjectures/pull/8501), [7716](https://github.com/google-deepmind/formal-conjectures/pull/7716) y [7888](https://github.com/google-deepmind/formal-conjectures/pull/7888).

## Repetición local

Desde la raíz, con Python 3.11 o posterior y las aserciones habilitadas, ejecutar

```sh
python3 scripts/replay4.py
python3 scripts/coverage.py
git diff --exit-code -- verification/resultados.csv
```

El primer programa vuelve a calcular las firmas y los controles de mcm, comprueba los 50 registros nuevos y las dependencias guardadas de las PR. También rehace los [experimentos](../research/check_lema.py) de 273, 287, 288, 291, 311, 317, 319, 321 y 324 y compara su salida completa con el [registro](check_lema.txt). El segundo comprueba la correspondencia de los registros de Lean con las declaraciones compiladas del proyecto y sus adaptaciones. La ejecución de estos programas por sí sola no vuelve a compilar Lean. Para eso están los flujos enlazados.

[Los resultados brutos de Lema](lema.json) conservan las entradas, los candidatos originales y el diagnóstico de dependencias del 263. El estado de candidato procede del momento del descubrimiento. El invariante del 276 se volvió a expresar sobre los enteros y se verificó en el [módulo de Lean](../ErdosResearch/LucasCover.lean). La auditoría del 263 deja abierta la rama de crecimiento divergente del mcm relativo sin la cota de error suficiente.
