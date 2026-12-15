# Problemas de Erdős en Lean 4

[Seguimiento de las 813 declaraciones](seguimiento.csv) · [Índice de los 522 problemas](INDICE.md) · [Código Lean](ErdosResearch) · [Revisión con Consensus](research/consensus.md)

**15 de diciembre de 2026.** El archivo original agrupaba 813 declaraciones de investigación en 522 números. Hay notas, cálculos o referencias específicas para **85 declaraciones de 66 números**. Quedan **728 declaraciones sin estudio matemático individual** en este proyecto. Algunos resultados parciales tratan casos finitos, otros dependen de hipótesis que se indican en la tabla. El recuento de lemas compilados incluye pasos auxiliares y reproducciones de pruebas previas.

## Resultados en Lean

| Erdős | Alcance que se ha comprobado | Prueba y contexto |
|---|---|---|
| 18 | **Las tres partes a, b y c.** Para todo $n$ suficientemente grande se tiene $h(n!)<(\log n)^6$. De ahí se deduce la cota subpolinómica y se obtienen infinitos números prácticos. Se usa el teorema de vinnor sobre sumas de divisores distintos. | [Lean 4.36](bridges/18/Proof.lean) · [Fuentes y reproducción](research/18.md) |
| 786(i) | **Respuesta negativa.** La densidad natural de un conjunto con la propiedad multiplicativa es como máximo $7/8$. Reproducción de la prueba de Declan Gessel. La cota $1/2$ y la parte finita tienen argumentos escritos aparte. | [Lean](ErdosResearch/BadPrimes.lean) · [Parte i](research/786.md) · [Parte ii](research/786-finite.md) |
| 409 | Para $n>0$, la iteración $m\mapsto\varphi(m)+1$ alcanza un primo en un índice $i$ con $i^2\le16n$. La búsqueda acotada calcula el primer índice. Da $O(\sqrt n)$ y $o(\sqrt n\log n)$, sin determinar el orden óptimo. | [Lean](ErdosResearch/Totient.lean) · [Estimación escrita](research/409.md) · [Refinamiento](research/409-sieve.md) |
| 422 | Si existe una sucesión total que satisface la recurrencia de Hofstadter, entonces $f(n)\le n$. Quedan pendientes la existencia y las preguntas sobre los valores omitidos. | [Lean](ErdosResearch/Hofstadter.lean) · [Nota](research/422.md) |
| 1056 | Productos de intervalos congruentes con uno para $k=4,5,6$. Hay certificados en Python para $2\le k\le14$. Falta el argumento para todo $k$. | [Lean](ErdosResearch/Intervals.lean) · [Certificados](research/1056.md) |
| 142 | Bajo la estimación cuantitativa publicada para progresiones aritméticas se obtiene $r_k(N)=o(N/\log N)$. Lean verifica la implicación analítica. La identificación de las definiciones se justifica por escrito. | [Lean](ErdosResearch/Progressions.lean) · [Deducciones](research/142.md) |
| 5 | Reducción a una condición de dilatación bajo la propiedad de cuatro puntos. Falta demostrar esa condición para los huecos entre primos. | [Lean](ErdosResearch/Gap.lean) · [Nota](research/5.md) · [Dependencia pendiente](verification/gap-audit.json) |
| 7 | Desigualdades auxiliares para estudiar sistemas de congruencias. La exclusión propuesta en la nota se apoya además en cálculos racionales. | [Lean](ErdosResearch/Cover.lean) · [Nota](research/7.md) |
| 9 | Lemas de admisibilidad modular. Una búsqueda independiente cubre los períodos del 1 al 359. Falta demostrar la densidad superior positiva. | [Lean](ErdosResearch/Powers.lean) · [Nota](research/9.md) |

## Contribuciones a Formal Conjectures

Las cuatro propuestas se enviaron en inglés y se limitan a los resultados indicados. Los enlaces muestran el estado de cada revisión. Las pruebas largas se documentan mediante sus fuentes.

| Problema | Propuesta | Compilación de Formal Conjectures |
|---|---|---|
| 18 | [PR 10569](https://github.com/google-deepmind/formal-conjectures/pull/10569) enlaza las tres pruebas existentes de Howe, Huffman, Kohlmeyer y Kruer. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49484500981) |
| 142 | [PR 10565](https://github.com/google-deepmind/formal-conjectures/pull/10565) documenta la variante `lower` a partir del teorema cuantitativo de OpenAI. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49481466273) |
| 409 | [PR 10566](https://github.com/google-deepmind/formal-conjectures/pull/10566) añade una cota cuantitativa para la terminación. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49482024844) |
| 1056 | [PR 10564](https://github.com/google-deepmind/formal-conjectures/pull/10564) verifica tres casos y corrige la notación del enunciado. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49481095251) |

## Recorrido por número

Los primeros veinte números del índice, del 5 al 36 con los saltos propios del archivo, cuentan con una nota o una referencia individual. Los números 5, 7, 9 y 18 figuran arriba.

- [10 y 11](research/10-11.md) incluyen comprobaciones exhaustivas por debajo de $2^{26}$ y estimaciones para listas fijas de desplazamientos.
- [12 y 20](research/early-results.md) recogen demostraciones externas y el paso a los enunciados del catálogo. La misma nota cubre 143(ii) y las tres variantes de 535.
- [13, 15, 17, 18 y 19](research/13-19.md) incluyen una reducción a huecos alternados, el recuento de primos de tipo *cluster* hasta un millón y una cota inferior para factoriales.
- [21, 23, 25, 28, 30, 32, 33 y 36](research/21-36.md) incluyen casos especiales, estimaciones y comparaciones de fuentes. El primer número sin una nota individual es el [39](enunciados/0039.md).
- [510](research/510.md) y [995 y 996](research/995-996.md) explican los contraejemplos y sus cuantificadores.
- [1142](research/1142.md) contiene una criba exacta para $2<n<2^{110}$. Los únicos valores hallados son $4,7,15,21,45,75,105$. La pregunta de infinitud sigue sin resolverse aquí.

[Referencias de terceros](research/external.md) reúne propuestas para 41 declaraciones. [Menciones en PR](research/pr-mentions.csv) recoge coincidencias textuales que pueden corresponder a discusiones o resultados auxiliares. [La revisión matemática](verification/review.md) detalla seis comprobaciones adicionales realizadas con asistencia de IA.

## Verificación

| Proyecto | Comprobación | Registro |
|---|---|---|
| Lean 4.34.1 y Mathlib | 39 declaraciones en ocho módulos, incluidas las 18 de la reproducción del 786(i). | [Compilación](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49483706178) · [Axiomas](verification/lean.txt) |
| Lean 4.36.0 y el proyecto de vinnor | Cinco declaraciones, incluidas las tres conclusiones del 18. El flujo recompila el teorema externo en una revisión fija. | [Compilación](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49484155345) · [Axiomas](verification/lean18.txt) |

En ambos proyectos, `#print axioms` solo registra `propext`, `Classical.choice` y `Quot.sound`. Las pruebas compiladas aquí no contienen `sorry` ni añaden axiomas. Las firmas originales en Markdown y los proyectos citados tienen su propio alcance.

Con elan instalado, estos comandos de Bash compilan el proyecto principal desde la raíz.

```sh
set -o pipefail
lake exe cache get
lake build 2>&1 | tee /tmp/erdos-build.log
python3 scripts/check_lean.py /tmp/erdos-build.log
```

El [problema 18](research/18.md) usa un entorno separado por la versión de Mathlib. Para repetir los nueve cálculos y pruebas de Python, con NumPy y SymPy instalados, ejecutar `python3 scripts/replay.py`. Los resultados se comparan con los archivos de [verification](verification).

## Fuentes y licencia

El [índice original](indice.csv) y los [enunciados](enunciados) conservan la selección de [Formal Conjectures del 12 de diciembre](https://github.com/google-deepmind/formal-conjectures/tree/14eb1c54bf0c1aa233582e763917bfcf506e9803). El [cotejo del día 15](verification/catalogue.md) detectó 12 firmas con cambios de texto. En la nueva revisión, 510 y 995 figuran como refutados y las otras 811 declaraciones conservan la etiqueta `research open`. Esa etiqueta puede ir por detrás de los resultados publicados.

El texto y el código de Formal Conjectures y la reproducción atribuida en `BadPrimes.lean` se distribuyen bajo [Apache 2.0](LICENSE). Las notas identifican las fuentes externas y sus autores. Se utilizó asistencia de IA para desarrollar código, contrastar enunciados y revisar argumentos. La comprobación de una demostración en Lean acredita su enunciado formal y las dependencias indicadas.
