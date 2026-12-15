# Problemas de Erdős en Lean 4

[Seguimiento de las 813 declaraciones](seguimiento.csv) · [Índice de los 522 problemas](INDICE.md) · [Código Lean](ErdosResearch) · [Bibliografía inicial](research/consensus.md) · [Segunda revisión](research/consensus-2.md) · [Comprobaciones](verification/round2.md)

**15 de diciembre de 2026.** El archivo original agrupaba 813 declaraciones de investigación en 522 números. Hay notas, cálculos o referencias específicas para **255 declaraciones de 184 números**. Quedan **558 declaraciones sin estudio matemático individual** en este proyecto. Algunos resultados parciales tratan casos finitos, otros dependen de hipótesis que se indican en la tabla. El recuento de lemas compilados incluye pasos auxiliares y reproducciones de pruebas previas.

## Cómo leer los resultados

[Resultados verificados](verification/resultados.csv) reúne **140 resultados Lean**. Los primeros **22** corresponden a declaraciones distintas del índice según la revisión matemática. Hay 7 respuestas afirmativas, 9 negativas y 6 respuestas a preguntas que pedían una función, una cota o una clasificación. Las demás filas incluyen lemas, comprobaciones finitas y extensiones. Cada fila enlaza el código en la revisión compilada y el registro de dependencias.

Las respuestas incluyen reproducciones y aplicaciones de trabajos anteriores. En particular, el 409 ofrece cotas explícitas sin determinar el orden óptimo. El 422 acota toda solución total que satisfaga la recurrencia, y deja abierta su existencia. En el 174, las dos refutaciones niegan las afirmaciones universales. Los nombres de los resultados se cotejan con los registros mediante `python3 scripts/coverage.py`. La correspondencia matemática de los enunciados se revisa por separado.

[Las quince propuestas a Formal Conjectures](#contribuciones-a-formal-conjectures) tienen su propio alcance y su propia verificación. Algunas actualizan referencias o incorporan resultados parciales. La aprobación corresponde a los revisores del proyecto.

## Cuarta ronda con Lema

La [revisión del catálogo](verification/lema-index.csv) cotejó las 813 firmas de origen. Se dedicó un estudio individual a otras **50 declaraciones de 29 problemas** entre el 263 y el 326. La primera pendiente en la selección es la del [329](enunciados/0329.md).

| Problema | Resultado de la ronda | Prueba o cálculo |
|---|---|---|
| 263(i) | Dos criterios suficientes de irracionalidad. Lean comprueba que la recurrencia desplazada no puede seguir a la de cuadrados con error relativo que tienda a cero. | [Nota](research/263.md) · [Lean](ErdosResearch/ReciprocalTail.lean) |
| 269 | El caso de los primos 2 y 3 refuta la variante de racionalidad universal. Se reproduce la prueba de Open Math Agents de timlantin basada en la factorización de Steve Fan. | [Lean](bridges/269/Proof.lean) · [Dependencias](verification/lean269.txt) |
| 273 y 274 | El mayor primo de un recubrimiento del 273 tendría que ser al menos 101. En el 274 se reducen ambas preguntas al caso finito. | [Pruebas](research/264-279.md) |
| 276 | Se demuestra la equivalencia con evitar simultáneamente cualquier conjunto finito de primos. Lema encontró además un invariante de grado cuatro, comprobado en Lean. | [Lean](ErdosResearch/LucasCover.lean) · [Registro de Lema](verification/lema.json) |
| 282 y 308 | Se reprodujeron dos pruebas de Ilia Pauzner. La variante de Graham falla para 1/119 y los enteros positivos representables del 308 forman un intervalo para cada N. | [Lean del 282](bridges/282/Proof.lean) · [Lean del 308](bridges/308/Proof.lean) |
| 287, 288 y 291 | Para el 287 se verifican hasta 28 términos. La variante existencial del 288 equivale a la de tres intervalos. Para el 291 se cuentan 138 902 casos hasta un millón. | [Nota](research/282-308.md) · [Lean del 288](ErdosResearch/IntegralIntervals.lean) |
| 311 a 326 | Entre otros resultados, se obtiene el mínimo del 311 para N = 40 y los máximos 12 y 16 del 319 y el 321 para N = 22. | [Argumentos](research/311-326.md) · [Cálculos](verification/check_lema.txt) |

Las tres respuestas completas añadidas son **reproducciones atribuidas** de variantes concretas. Las PR nuevas del 276 y del 288 aportan reducciones y mantienen abiertas las preguntas. [Método, fuentes y controles de esta ronda](verification/round4.md).

## Tercera ronda

Esta ronda añade 50 declaraciones y completa la primera revisión individual de la selección hasta el 261. Al terminar esa revisión quedaba pendiente el [263](enunciados/0263.md). Las rondas segunda y tercera añaden en conjunto 120 declaraciones con algún trabajo documentado. La columna `trabajo` del [seguimiento](seguimiento.csv) indica el alcance en cada caso. Una referencia, un lema auxiliar o una comprobación finita no cuentan como una solución general.

| Erdős | Resultado y alcance | Evidencia |
|---|---|---|
| 155 | Para todo $N\ge 1$ se verifica $F(N+2)\le F(N)+1$. Falta el salto arbitrario. | [Lean](bridges/155/Proof.lean) · [Nota](research/151-170.md) |
| 160 | La cota superior se verifica a partir de la prueba de Mira Leung. La inferior se deduce por escrito de Bloom y Sisask. | [Lean](bridges/160/Proof.lean) · [Argumentos](research/151-170.md) |
| 168 | El cálculo racional sitúa la densidad entre 0,800965755003 y 0,800965755009. Si es racional, su denominador es al menos 376.493. La irracionalidad sigue pendiente. | [Cálculo](research/168.md) · [Implicación en Lean](ErdosResearch/Window.lean) |
| 174 | Lean verifica la clasificación de OpenAI adaptada a conjuntos, la refutación de Graham de Pálvölgyi formalizada por Mira Leung y la refutación de Leader–Russell–Walters mediante cuatro puntos en una circunferencia. | [Pruebas y procedencia](research/174.md) · [Axiomas](verification/lean174lrw.txt) |
| 203 | Una misma progresión de multiplicadores sirve para ambos ejes y dos familias infinitas de pares de exponentes. Una subprogresión cubre además el cuadrado de 0 a 64. Falta cubrir todos los pares con un solo multiplicador. | [Lean](ErdosResearch/Strips.lean) · [Certificado](verification/check203.txt) |
| 205 y 208 | Hasta cien millones se encuentran 2.038 excepciones impares en el 205. El mayor salto completo entre enteros libres de cuadrados es 10. | [Criba](research/check205.cpp) · [Registro](verification/check205.txt) |
| 217 | Lean certifica distancias y determinantes para tamaños de 1 a 8. Para 9 se descartan dos retículos con diámetro a lo sumo 7 mediante búsqueda finita. | [Lean](ErdosResearch/Crescent.lean) · [Alcance geométrico](research/217-238.md) |
| 218 y 234 | Las dos preguntas de densidad del 218 son equivalentes. En el 234 bastaría probar existencia para umbrales racionales. Ambas deducciones usan una criba y se detallan por escrito. | [Argumentos](research/217-238.md) · [Recuentos](verification/check218.txt) |
| 241 | Se determinaron los máximos exactos de orden 3 hasta $N=100$. El primer conjunto de tamaño 7 aparece en $N=83$. | [Tabla](verification/check241.txt) · [Método](research/241-257.md) |
| 242 | Para $n>2$ con $n\not\equiv1\pmod{24}$ hay una expansión de $4/n$ en tres fracciones unitarias distintas. La variante de Schinzel se cumple para numeradores 1, 2 y 3. | [Lean](ErdosResearch/Fractions.lean) · [Fórmulas](research/241-257.md) |
| 249 y 251 | Se descartan los denominadores hasta $10^{10000}$ en ambas series. La irracionalidad sigue pendiente. | [Cálculo](research/check249.py) · [Registro](verification/check249.txt) |
| 261 | Se verificaron descomposiciones finitas para cada entero de 1 a 1.000.000. El número 1 tiene al menos 32.768 representaciones infinitas distintas. La prueba escrita usa 15 decisiones binarias comprobadas mediante dos recurrencias. Falta demostrar la existencia de un racional con un continuo de representaciones. | [Pruebas](research/261.md) · [Barrido](verification/check261.txt) · [Bifurcaciones](verification/branch261.txt) |

## Segunda ronda

Hay una nota individual o una referencia para cada enunciado incluido en la selección hasta el 148. Esta ronda añadió 70 declaraciones. Algunas notas contienen demostraciones de casos concretos y otras explican la dificultad que falta resolver. Las atribuciones y versiones se detallan en [la auditoría](verification/round2.md).

| Erdős | Resultado y alcance | Evidencia |
|---|---|---|
| 60 | Respuesta negativa para la cota de copias de un ciclo de cuatro vértices. Prueba de Mira Leung. | [Lean](bridges/60/Proof.lean) · [Nota](research/59-65.md) |
| 66 | Con el teorema de Chengyi Fang, se verifican el límite uno y la existencia de un límite no nulo. Con un conjunto arbitrario, los límites reales posibles son exactamente los no negativos. | [Lean](bridges/66/Proof.lean) · [Nota](research/66-80.md) |
| 70 | La variante `omega_one` queda refutada ya para cuatro. Las otras dos preguntas se estudian aparte. | [Lean](bridges/70/Proof.lean) · [Nota](research/66-80.md) |
| 74 | La cota de borrado de raíz cuadrada implica colorabilidad finita. Refutación de preternatural-tocsin. | [Lean](bridges/74/Proof.lean) · [Nota](research/66-80.md) |
| 96 | No existe una cota lineal para el número de pares a distancia uno en posición convexa. Prueba de Kruer, Kohlmeyer y Price. | [Lean](bridges/96/Proof.lean) · [Nota](research/81-100.md) |
| 114 | Zhang demuestra la desigualdad para todo grado positivo. La PR enlaza su prueba y el registro del autor. La recompilación independiente sigue pendiente. | [Lean](bridges/114/Proof.lean) · [Nota](research/101-114.md) · [Ejecución](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49487495910) |
| 123 | Se verifica la variante `powers_2_3_5_snug` mediante el resultado de Principia Math. | [Lean](bridges/123/Proof.lean) · [Nota](research/120-137.md) |
| 124 | Con bases 3, 4 y 5 y exponentes positivos se representan todos los enteros desde 80. Lean comprueba además que 79 queda fuera. En familias finitas de bases se certifican también miles de casos mediante un argumento de prolongación. Falta la afirmación general. | [Lean](ErdosResearch/ThreeBases.lean) · [Demostración](research/124.md) · [Cálculos](verification/check124.txt) |
| 137 | Verificamos la variante de factores primos de exponente uno a partir de la prueba de Sigurd Høystad. Deducimos que solo hay un número finito de pares de longitud y comienzo que darían un producto potente. Queda por decidir si existe alguno. | [Lean](bridges/137/Proof.lean) · [Nota](research/120-137.md) |

## Resultados de la primera ronda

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

Las quince propuestas se enviaron en inglés y se limitan a los resultados indicados. Los enlaces muestran el estado de cada revisión. Las pruebas largas se documentan mediante sus fuentes.

| Problema | Propuesta | Compilación de Formal Conjectures |
|---|---|---|
| 18 | [PR 10569](https://github.com/google-deepmind/formal-conjectures/pull/10569) enlaza las tres pruebas existentes de Howe, Huffman, Kohlmeyer y Kruer. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49484500981) |
| 59 | [PR 10570](https://github.com/google-deepmind/formal-conjectures/pull/10570) demuestra la cota inferior por subgrafos y cita la estimación de Yang para los ciclos de longitud cuatro. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49487943355) |
| 65 | [PR 10571](https://github.com/google-deepmind/formal-conjectures/pull/10571) aclara cómo se aplica la cota para ciclos cuando la parte menor es grande. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49487956528) |
| 66 | [PR 10574](https://github.com/google-deepmind/formal-conjectures/pull/10574) enlaza el caso de límite uno. La cuestión principal está anunciada por el autor en el [aviso 10273](https://github.com/google-deepmind/formal-conjectures/issues/10273). | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49489139707) |
| 74 | [PR 10572](https://github.com/google-deepmind/formal-conjectures/pull/10572) corrige el signo y enlaza la refutación de la variante de raíz cuadrada. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49487969605) |
| 114 | [PR 10573](https://github.com/google-deepmind/formal-conjectures/pull/10573) enlaza la demostración de Zhang para todos los grados positivos. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49487976817) |
| 142 | [PR 10565](https://github.com/google-deepmind/formal-conjectures/pull/10565) documenta la variante `lower` a partir del teorema cuantitativo de OpenAI. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49481466273) |
| 148 | [PR 10575](https://github.com/google-deepmind/formal-conjectures/pull/10575) actualiza la cota para el doble logaritmo del recuento de fracciones egipcias. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49490887716) |
| 155 | [PR 10578](https://github.com/google-deepmind/formal-conjectures/pull/10578) demuestra en Lean la cota para dos pasos en conjuntos de Sidon. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49493626190) |
| 168 | [PR 10576](https://github.com/google-deepmind/formal-conjectures/pull/10576) cita la fórmula explícita de Li, Li y Yang para la densidad. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49493210660) |
| 174 | [PR 10580](https://github.com/google-deepmind/formal-conjectures/pull/10580) incorpora el criterio tensorial y corrige el alcance de la negación de Leader–Russell–Walters. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49495724302) |
| 276 | [PR 10587](https://github.com/google-deepmind/formal-conjectures/pull/10587) caracteriza la obstrucción mediante conjuntos finitos de primos. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49511497613) |
| 288 | [PR 10588](https://github.com/google-deepmind/formal-conjectures/pull/10588) reduce la variante existencial a tres intervalos. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49511504294) |
| 409 | [PR 10566](https://github.com/google-deepmind/formal-conjectures/pull/10566) añade una cota cuantitativa para la terminación. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49482024844) |
| 1056 | [PR 10564](https://github.com/google-deepmind/formal-conjectures/pull/10564) verifica tres casos y corrige la notación del enunciado. | [Acciones](https://github.com/google-deepmind/formal-conjectures/actions/runs/49481095251) |

## Recorrido por número

Se conserva la numeración del archivo original, incluidos sus saltos. Los números 5, 7, 9 y 18 figuran arriba.

- [10 y 11](research/10-11.md) incluyen comprobaciones exhaustivas por debajo de $2^{26}$ y estimaciones para listas fijas de desplazamientos.
- [12 y 20](research/early-results.md) recogen demostraciones externas y el paso a los enunciados del catálogo. La misma nota cubre 143(ii) y las tres variantes de 535.
- [13, 15, 17, 18 y 19](research/13-19.md) incluyen una reducción a huecos alternados, el recuento de primos de tipo *cluster* hasta un millón y una cota inferior para factoriales.
- [21, 23, 25, 28, 30, 32, 33 y 36](research/21-36.md) incluyen casos especiales, estimaciones y comparaciones de fuentes.
- [39 a 44](research/39-44.md) estudian conjuntos de Sidon y sumas de tres términos.
- [49 a 52](research/49-52.md) comprueban todos los prefijos hasta cien millones en el 49 y dos preimágenes mínimas en el 51. El módulo [FarProducts](ErdosResearch/FarProducts.lean) trata el problema 52 de conjuntos producto.
- [59 a 65](research/59-65.md) tratan grafos extremales y ciclos. [66 a 80](research/66-80.md) incluyen la exclusión exacta de denominadores hasta $10^{10000}$ en el 68.
- [81 a 100](research/81-100.md) incluyen un grafo de 48 vértices sin ciclos de longitud cuatro y una cota para el número de minimizadores del 91.
- [101 a 114](research/101-114.md) muestran la equivalencia del 101 y la variante de cinco puntos del 102.
- [120 a 137](research/120-137.md) incluyen los tres enunciados de densidad del 125 y [los certificados del 124](research/124.md).
- [138 a 148](research/138-148.md) incluyen el recuento de progresiones de primos consecutivos hasta mil millones y la relación entre las preguntas de existencia e infinitud del 141.
- [151 a 170](research/151-170.md) incluyen el caso de dos pasos del 155 y [el cálculo de la densidad del 168](research/168.md).
- [174](research/174.md) detalla las tres variantes de configuraciones de Ramsey y los autores de las pruebas usadas.
- [188 a 213](research/188-213.md) incluyen dos familias de exponentes del 203, las excepciones impares del 205 y la implicación del 212 al 213.
- [217 a 238](research/217-238.md) incluyen los certificados geométricos, la densidad nula de empates del 218 y una reducción del 234 a umbrales racionales.
- [241 a 257](research/241-257.md) estudian conjuntos con sumas distintas, fracciones unitarias, densidad y series.
- [261](research/261.md) separa las descomposiciones finitas de las infinitas y relaciona la segunda pregunta con la sucesión A064456.
- [263](research/263.md) y [264 a 279](research/264-279.md) tratan series, familias de conjuntos y recubrimientos.
- [282 a 308](research/282-308.md) comparan los algoritmos voraces, los intervalos y las condiciones aritméticas.
- [311 a 326](research/311-326.md) distinguen relaciones mínimas, subsumas distintas y multiplicidades de representaciones.
- [510](research/510.md) y [995 y 996](research/995-996.md) explican los contraejemplos y sus cuantificadores.
- [1142](research/1142.md) contiene una criba exacta para $2<n<2^{110}$. Los únicos valores hallados son $4,7,15,21,45,75,105$. La pregunta de infinitud sigue sin resolverse aquí.

[Referencias de terceros](research/external.md) reúne propuestas para 41 declaraciones. [Menciones en PR](research/pr-mentions.csv) recoge coincidencias textuales que pueden corresponder a discusiones o resultados auxiliares. [La revisión matemática](verification/review.md) detalla seis comprobaciones adicionales realizadas con asistencia de IA.

## Verificación

| Proyecto | Comprobación | Registro |
|---|---|---|
| Lean 4.34.1 y Mathlib | 110 declaraciones en 23 módulos, incluidas las 18 de la reproducción del 786(i). | [Compilación](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49509604033) · [Axiomas](verification/lean.txt) |
| Lean 4.36.0 y el proyecto de vinnor | Cinco declaraciones, incluidas las tres conclusiones del 18. El flujo recompila el teorema externo en una revisión fija. | [Compilación](https://github.com/AItoBit/Erdos-problemas-abiertos/actions/runs/49484155345) · [Axiomas](verification/lean18.txt) |

Los [proyectos de las rondas segunda y tercera](verification/round2.md) se comprueban por separado por sus distintas versiones de Lean y Mathlib. En las comprobaciones superadas, las dependencias se limitan a `propext`, `Classical.choice` y `Quot.sound`. Los ocho certificados del 217 no dependen de ningún axioma. Las pruebas compiladas aquí no contienen `sorry` ni añaden axiomas. Las firmas originales en Markdown y los proyectos citados tienen su propio alcance.

Con elan instalado, estos comandos de Bash compilan el proyecto principal desde la raíz.

```sh
set -o pipefail
lake exe cache get
lake build 2>&1 | tee /tmp/erdos-build.log
python3 scripts/check_lean.py /tmp/erdos-build.log
```

El [problema 18](research/18.md) usa un entorno separado por la versión de Mathlib. Para repetir los nueve cálculos y pruebas de Python, con NumPy y SymPy instalados, ejecutar `python3 scripts/replay.py`. Los seis cálculos adicionales se reproducen con `python3 scripts/replay2.py` y un compilador C++17. Para los certificados del 168 al 261 se usa `python3 scripts/replay3.py` con Python 3.10 o posterior y C++17. Para la cuarta ronda, ejecutar `python3 scripts/replay4.py` con Python 3.11 o posterior. Los cuatro programas contrastan los resultados con los registros guardados.

## Fuentes y licencia

El [índice original](indice.csv) y los [enunciados](enunciados) conservan la selección de [Formal Conjectures del 12 de diciembre](https://github.com/google-deepmind/formal-conjectures/tree/14eb1c54bf0c1aa233582e763917bfcf506e9803). El [cotejo del día 15](verification/catalogue.md) detectó 12 firmas con cambios de texto. En la nueva revisión, 510 y 995 figuran como refutados y las otras 811 declaraciones conservan la etiqueta `research open`. Esa etiqueta puede ir por detrás de los resultados publicados.

El texto y el código de Formal Conjectures y la reproducción atribuida en `BadPrimes.lean` se distribuyen bajo [Apache 2.0](LICENSE). Las notas identifican las fuentes externas y sus autores. Se utilizó asistencia de IA para desarrollar código, contrastar enunciados y revisar argumentos. La comprobación de una demostración en Lean acredita su enunciado formal y las dependencias indicadas.
