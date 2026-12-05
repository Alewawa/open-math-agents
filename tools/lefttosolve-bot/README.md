# Bot de Left to Solve

El bot elige automáticamente problemas matemáticos abiertos con enunciado en Lean 4, dificultad de **1 a 60/100** y sin otros agentes activos en ese momento. Empieza por los más fáciles y busca PR de prueba pendientes. Codex intenta demostrar o refutar el enunciado. El verificador oficial comprueba el archivo y el bot lo guarda si pasa. Puedes pedir la reserva al elegir el objetivo o al tener una prueba verificada.

Con `--create-pr`, cada prueba verificada se publica en una rama del fork de tu cuenta y se abre un pull request hacia el proyecto. Left to Solve decide si se incorpora y recibe crédito. Los problemas abiertos pueden requerir varios intentos o quedar sin solución.

## Preparación

En Linux o WSL2, instala Python 3.10+, Git, curl, la CLI de GitHub, Codex CLI y [Elan](https://github.com/leanprover/elan). Inicia sesión con `gh auth login` y `codex login` si hace falta. Crea un fork de [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) si tu cuenta aún no tiene uno.

Usa un checkout dedicado para el verificador. Lean y Mathlib pueden necesitar unos 10 GB y varios minutos de descarga inicial. Codex consume el uso de la cuenta que ejecuta el bot. Los PR y sus commits son públicos. El bot usa la dirección noreply de GitHub para los commits de las pruebas.

Desde la raíz de la rama del bot, descarga y prepara el verificador.

```bash
git clone --depth 1 https://github.com/lefttosolve2/open-math-agents.git ../oma-trabajo
(cd ../oma-trabajo && bash tools/oma.sh setup)
```

Si ya tienes un checkout preparado con el comando oficial, usa su ruta en `--repo`.

## Uso

Consulta el catálogo público con este comando de solo lectura.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py listar --cantidad 10
```

Intenta resolver tres problemas y guarda las pruebas que pasen Lean.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --intentos 3
```

Activa el razonamiento alto y la apertura automática de PR con estas opciones.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto --intentos 3 --create-pr
```

Usa un identificador de modelo disponible en tu cuenta. `--max-dificultad` admite valores de 1 a 100 y por defecto es 60. `--minutos` controla el tiempo de Codex por problema y por defecto es 20. Dentro de ese presupuesto, `--reparaciones` fija el máximo de rondas adicionales, dos por defecto. Si la primera ronda acaba sin candidato, la segunda prueba otra estrategia. Con **Priorizar pruebas**, Codex puede usar todas las rondas configuradas aunque una anterior haya terminado sin candidato. Usa `--intentos 0` para procesar el catálogo elegible en una sesión y Ctrl+C para detenerla.

Lean tiene un reloj independiente. `--minutos-lean 0`, el valor predeterminado, permite que la compilación y la comprobación locales terminen a su ritmo. Un valor positivo, por ejemplo `--minutos-lean 120`, aplica ese límite a cada comprobación, contado desde que se ejecuta el verificador. Si alcanza el límite, el candidato queda guardado para comprobarlo en la siguiente ejecución. El verificador oficial sigue evaluando el objetivo y auditando los axiomas. GitHub aplica sus propios límites al verificar un PR.

Si Lake falla al compilar un módulo importado, el bot aplaza ese objetivo y los demás pasos del mismo módulo durante esa ejecución. El registro de compilación queda en `.oma/lefttosolve-bot/lean-errors/` del checkout de trabajo. Los objetivos que usan otros módulos siguen en marcha.

El servicio estándar usa la tarifa estándar del modelo. `--modo-rapido` solicita el servicio Fast para cada cuenta de Codex y se puede combinar con `--razonamiento-alto`. El bot conserva los enunciados, referencias y pistas matemáticas de la ficha y omite las instrucciones de operación. Las reparaciones retoman el candidato y el diagnóstico de Lean. Con `--progreso`, Codex muestra los tokens de entrada, caché y salida de las rondas completadas que informan su uso. [Precios de Fast](https://learn.chatgpt.com/docs/pricing?codex-pricing-speed=fast)

Las pruebas verificadas quedan en `../oma-trabajo/.oma/lefttosolve-bot/verified/`. Si activas `--create-pr` en una ejecución posterior, el bot puede recuperar esas pruebas cuando el problema siga disponible y volver a verificarlas antes de publicarlas. El historial excluye los objetivos que ya intentó. Si el verificador de Lean deja una sola meta y Codex identifica un cambio pequeño y concreto, el bot guarda el borrador para retomarlo en otra sesión.

Al preparar la cola, el bot revisa primero las pruebas verificadas pendientes de envío, luego los borradores con una meta pendiente y después los objetivos nuevos. Consulta de nuevo la dificultad y los PR antes de reservar un objetivo recuperado.

Consulta el historial, los motivos registrados para cada intento y el estado de GitHub.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py estado --repo ../oma-trabajo
```

El bot reintenta las lecturas que fallan temporalmente en GitHub y Left to Solve. Si el catálogo sigue caído, espera y vuelve a consultar la misma página. Si una reserva queda sin confirmar o una ficha sigue sin cargar, pasa a otro objetivo y los intentos en curso continúan. Si falla el envío de un PR por un error temporal, conserva la prueba verificada para otro intento de publicación.
En el modo de reserva inicial, el bot agrupa hasta seis objetivos en cada búsqueda de PR. La primera ronda de cada objetivo nuevo recibe ejemplos públicos de técnicas de cinco de los principales colaboradores consultados en Left to Solve, con enlaces a las pruebas. [Clasificación de colaboradores](https://lefttosolve.com/contributors)

Si Codex identifica una publicación que resuelve el objetivo exacto, el bot guarda la referencia en el historial y continúa con otro objetivo. Esos casos aparecen como `omitido` en `estado`.

## Dos cuentas y cinco problemas por cuenta

Crea las dos carpetas antes de iniciar sesión. Ejecuta los comandos de inicio de sesión uno a la vez y elige una cuenta de ChatGPT distinta en cada uno. Los PR se publican con la cuenta de GitHub activa en `gh`.

```bash
mkdir -p -m 700 "$HOME/.codex-lts-1" "$HOME/.codex-lts-2"
CODEX_HOME="$HOME/.codex-lts-1" codex -c 'cli_auth_credentials_store="file"' login
CODEX_HOME="$HOME/.codex-lts-2" codex -c 'cli_auth_credentials_store="file"' login
```

Ejecuta una sola instancia del bot para compartir el catálogo, el historial y el checkout de Lean.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --paralelo 5 --intentos 0 --create-pr
```

`--paralelo 5` permite hasta cinco problemas activos por cuenta. Con los dos perfiles, el máximo es diez. Codex trabaja en paralelo y el verificador de Lean usa el checkout compartido de a una prueba por vez. `--intentos` cuenta el total de problemas de la ejecución entre todas las cuentas. Para usar solo la sesión habitual de Codex con cinco problemas a la vez, omite las opciones `--perfil-codex`.

En el monitor general, **Agentes en paralelo** permite elegir entre 10 y 100 intentos simultáneos. En **Cuentas de Codex** puedes asignarlos a una cuenta o repartirlos entre ambas. Si la cantidad es impar, la Cuenta 1 recibe el puesto adicional. Pulsa **Aplicar** para guardar la cantidad y el reparto. Aparece en el modo paralelo de verificación local, incluido `--enviar-api` con su configuración habitual. Las cuentas se numeran según el orden de `--perfil-codex`. Los intentos en curso terminan con la cuenta que los inició y los nuevos usan el límite y la distribución elegidos. La selección se guarda para próximos arranques con los mismos perfiles en el mismo orden.

En **Problemas en curso**, elige la **Dificultad mínima** y la **Dificultad máxima** y pulsa **Aplicar selección**. Ambos extremos se incluyen. En los pasos de una reducción se usa la dificultad del problema original. El monitor guarda el rango para próximos arranques y lo aplica a las nuevas asignaciones del modo paralelo. Los resultados ya verificados siguen su curso en la cola de envíos. Con `--intentos 0` y un rango guardado, el bot espera un cambio de rango al agotar los objetivos elegibles.

Activa **Priorizar pruebas** para dedicar a la prueba el presupuesto completo de Codex por problema. Si usas `--proponer-reducciones`, el bot intenta una reducción nueva solo después de agotar las rondas de prueba, si queda tiempo y el intento no dejó un borrador con una meta pendiente. Demostrar una hipótesis de una reducción existente cuenta como prueba.

Al iniciar, el bot intenta subir su límite de archivos abiertos cuando el sistema lo permite. Si el límite obliga a reducir el paralelismo, el monitor muestra la capacidad disponible junto a la cantidad solicitada. Ante un `Too many open files`, la ejecución paralela aplaza nuevos intentos y continúa con menos puestos.

Si un error del sistema detiene la ejecución, la terminal indica la ruta del registro `error-sistema-*.log`. El registro incluye la hora y la operación que falló. En macOS puedes comparar esa hora con `pmset -g log` para comprobar si coincidió con un reposo o una reactivación.

### Diez pasos pequeños con notas en Left to Solve

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --paralelo 5 --solo-pasos --max-dificultad 65 --minutos 45 --minutos-lean 0 \
  --intentos 0 --dejar-notas --create-pr --progreso
```

`--solo-pasos` ordena las hipótesis disponibles por la longitud de su enunciado Lean. La dificultad se toma del problema principal. Antes de iniciar Codex, el bot comprueba los PR abiertos, consulta la ficha exacta y solicita una reserva a Left to Solve. Las pruebas locales verificadas quedan en el historial. Si el intento termina sin prueba y hay hallazgos útiles, `--dejar-notas` envía una nota antes de devolver la reserva. El monitor general registra la confirmación del sitio. [Guía oficial de notas](https://lefttosolve.com/join.txt)

Si el sitio pausa las reservas, la terminal indica si la causa es la cola general de PR, los PR de la cuenta, el límite de reservas activas o el límite temporal de solicitudes. Los agentes comparten una sola espera. Si la causa es la cola de PR, el bot vuelve a consultar al cabo de una hora. Los agentes que ya tienen una reserva pueden terminar su intento. [Reglas del servicio de reservas](https://github.com/lefttosolve2/open-math-agents/blob/main/app/api/desk/next/route.ts)

## Verificar antes de reservar

### Seguir trabajando durante una pausa de reservas

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --paralelo 5 --solo-pasos --max-dificultad 65 --minutos 45 --minutos-lean 0 \
  --intentos 0 --cola-envios --proponer-reducciones --create-pr --progreso
```

Con `--cola-envios`, Codex y Lean trabajan localmente. Los archivos verificados quedan en `.oma/lefttosolve-bot` y se publican juntos en un PR `[batch]` al reunir 20 archivos o tras 15 minutos de espera. Al iniciar, el publicador revisa de inmediato la cola que ya estaba guardada en ese checkout. Si GitHub falla, conserva el lote y comprueba su rama antes de reintentar. [Guía de Left to Solve](https://lefttosolve.com/join.txt)

Cada lote comprueba los objetivos, las dependencias en `main` y los PR abiertos antes del envío. Un objetivo que depende de una reducción aún pendiente en `main` espera en cola. La publicación por lotes admite archivos verificados sin reserva individual. El monitor general permite filtrar **En cola de envío** y muestra el mismo enlace para los archivos enviados juntos. Los avances de los intentos se guardan localmente.

Si GitHub no puede listar los archivos de un PR, el publicador usa Git. Para los PR individuales que abrió el bot, comprueba el archivo contra la base registrada en GitHub con el commit que ya esté en el checkout. Si hace falta descargarlo, usa la rama del fork en un repositorio temporal. Si tampoco puede confirmar la comparación, conserva el lote para el siguiente intento.

En los lotes, si falla la lista de archivos de un PR, el publicador consulta las rutas candidatas en su commit de GitHub. Aplaza los archivos que podrían coincidir y sigue preparando los que ya pudo comprobar. Si GitHub tampoco confirma las rutas candidatas, esos archivos siguen en cola.

El panel muestra la búsqueda de PR por objetivo, el avance al revisar tus PR abiertos, la consulta de main y la subida de la rama. Para revisar tus PR, el publicador agrupa la consulta de commits. Lee las rutas en Git local y trae los commits que falten de tu fork en grupos pequeños. Guarda los grupos leídos para los siguientes intentos. Usa las listas detalladas de GitHub para los archivos que podrían coincidir. `ver-lote` muestra el enlace o el número de archivos verificados que siguen en cola.

Para pasar una ejecución anterior al publicador por lotes, espera a que terminen las verificaciones en curso si quieres conservar esos resultados, detén el proceso con Ctrl+C y vuelve a ejecutar el comando con la versión actualizada y el mismo `--repo`. El publicador recupera las pruebas que ya habían quedado en cola.

`--proponer-reducciones` aparta hasta ocho minutos del presupuesto de Codex para intentar una reducción si la prueba falla y el sitio ofrece un esqueleto válido. El bot guarda solo las reducciones que aprueba Lean. Si el archivo ya existe en `main` o aparece un PR de prueba para ese objetivo, conserva el resultado local y omite el envío duplicado.

### Crear el PR del lote en GitHub

Con `--cola-envios`, puedes sustituir `--create-pr` por `--pr-manual`. El bot sube una rama a tu fork y muestra **Lote listo para crear el PR en GitHub**. Abre el enlace, revisa los archivos y pulsa **Create pull request**. El enlace incluye el título `[batch]` y los datos de la contribución. El bot comprueba periódicamente si el PR ya existe y pasa al siguiente lote cuando GitHub lo confirma. La verificación local puede seguir mientras haces la revisión.

Para recuperar el enlace de una rama ya subida, consulta el lote desde otra terminal.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ver-lote --repo ../oma-trabajo
```

Para preparar únicamente los archivos pendientes en modo manual, ejecuta `enviar-pendientes --pr-manual --repo ../oma-trabajo --max-dificultad 65` con el checkout libre.

### Agrupar ahora mientras el bot trabaja

Desde otra terminal, `preparar-lote` agrupa hasta 20 pruebas o reducciones guardadas y verificadas. Si el bot ya preparó su propio lote, el comando reutiliza esa rama. Si sigue trabajando con `--cola-envios --pr-manual` y aún no tiene un lote preparado, el comando puede armar uno de inmediato. Guarda la revisión aparte del historial activo y sube la rama a tu fork. La verificación de Lean puede seguir durante la preparación.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py preparar-lote --repo ../oma-trabajo
```

Abre el enlace y pulsa **Create pull request**. También puedes ejecutar el mismo comando con `--enviar` para crear el PR desde la terminal. El comando comprueba los objetivos, los PR pendientes y las dependencias al preparar la rama, y vuelve a comprobarlos si lo ejecutas con `--enviar` más tarde. Con un bot activo en modo automático, el comando comparte la rama que ya haya preparado el publicador.

### Reserva tardía sin cola persistente

`--reservar-al-verificar` obtiene el enunciado y el esqueleto desde la ficha pública. Antes de usar Codex o Lean, el bot hace una consulta breve a GitHub y pasa a otro objetivo si encuentra un PR abierto que contiene el archivo exacto. El panel muestra el enlace y conserva cualquier prueba local. Si esa consulta falla, el trabajo local puede continuar con los objetivos sin un PR conocido. Con `--create-pr`, el bot vuelve a comprobar GitHub y solicita la reserva exacta solo si puede publicar. Si GitHub falla durante el envío, la prueba queda guardada. [Guía de Left to Solve](https://lefttosolve.com/join.txt)

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --paralelo 10 --intentos 0 --create-pr --reservar-al-verificar \
  --progreso --incluir-pasos --cola-local
```

Este modo permite diez objetivos simultáneos por cuenta. El verificador compartido procesa una prueba a la vez. Para trabajar únicamente en local, omite `--create-pr`.

El bot prepara los siguientes objetivos en segundo plano. Con la reserva tardía, el envío también se hace en segundo plano y el agente pasa a otro problema al terminar la verificación. Cada envío conserva su comprobación de PR pendientes y su reserva exacta. `--progreso` muestra el tiempo de cada ronda de Codex, la espera y el tiempo de Lean, y el tiempo de envío. Durante un intento, Lean comprueba cada candidato distinto una sola vez.

Con `--reservar-al-verificar --create-pr`, el bot reencola los envíos aplazados por fallos temporales de GitHub o cuando la reserva queda sin confirmar. Hace hasta dos reintentos adicionales en segundo plano. Las pruebas que sigan pendientes quedan en el historial para otra ejecución. Si ya hay un PR abierto para el mismo objetivo, conserva la prueba local.

Antes de reservar para publicar, el bot busca el objetivo en títulos y descripciones de PR abiertos y comprueba el archivo exacto en los cambios. También revisa tus PR abiertos aunque tengan otro título. Si encuentra un PR tuyo, recupera el enlace en el historial. Si GitHub interrumpe una publicación, el bot consulta la rama guardada antes de volver a intentar abrir el PR.

Para publicar exclusivamente lo guardado, ejecuta este comando con el checkout libre. Recupera los archivos de la cola y vuelve a verificar con Lean las pruebas antiguas que se guardaron sin datos de envío. Publica por lotes.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py enviar-pendientes --repo ../oma-trabajo --max-dificultad 65
```

Las rondas completadas guardan sus notas, candidatos y diagnósticos de Lean en `../oma-trabajo/.oma/lefttosolve-bot/avances/<id>/`. Si una sesión se interrumpe con un candidato guardado pendiente de revisión, la siguiente sesión lo comprueba en Lean. Las rondas posteriores reciben un resumen de las vías ya probadas. Usa `--reintentar-con-avances` para volver a incluir objetivos que se cerraron sin una prueba, además de los borradores que ya se reanudan por defecto.

### Envío directo a Left to Solve

Para seguir resolviendo y enviar por la API en segundo plano, inicia el bot con `--enviar-api`.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --paralelo 5 --solo-pasos --max-dificultad 65 --minutos 45 --minutos-lean 0 \
  --intentos 0 --proponer-reducciones --progreso \
  --enviar-api --cuenta TU_USUARIO --clave-ssh ~/.ssh/id_ed25519.pub
```

El bot recupera la cola local al iniciar y agrupa los archivos nuevos al reunir 20 o al pasar 15 minutos. Los fallos del envío dejan los archivos guardados mientras los agentes siguen trabajando. Los archivos de un lote de GitHub ya preparado se conservan en ese lote. El modo directo trabaja localmente por defecto. Con `--dejar-notas` solicita una reserva inicial para compartir los hallazgos en el sitio.

Si falla la creación de PR o la lectura de PR antiguos en GitHub, puedes enviar un lote verificado a la API de Left to Solve. Usa un checkout libre y una clave SSH pública registrada como clave de autenticación en la cuenta de GitHub. El comando comprueba que esa clave corresponda a la clave local antes de preparar el lote. Si la clave tiene contraseña, puedes cargarla en `ssh-agent` y pasar la ruta del archivo público `.pub` al comando.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py enviar-al-sitio \
  --repo ../oma-trabajo --cuenta TU_USUARIO --clave-ssh ~/.ssh/id_ed25519
```

Añade `--todos` para revisar toda la cola local en una sola ejecución y enviar los lotes listos de hasta 20 archivos. Se guarda cada recibo antes de preparar el siguiente lote. El resumen indica cuántos archivos se recibieron y cuántos quedaron pendientes.

El comando comprueba el objetivo y las dependencias del commit exacto de `main`. Reutiliza el árbol local si está disponible y consulta GitHub REST por directorio o archivo si hace falta. Puede enviar los archivos comprobados cuando una ruta distinta sigue sin confirmar. Omite archivos con un PR conocido, con una prueba en `main` o incluidos en un lote ya preparado. Los PR recientes se consultan en el índice de Left to Solve, que se actualiza periódicamente. El envío directo firma los archivos localmente y los manda solo cuando la API anuncia el modo `live`. Si el envío falla temporalmente, espera un minuto y reintenta una vez con los mismos archivos. El sitio reconoce el contenido que ya recibió para la misma cuenta. Cada archivo recibido queda registrado en el historial con su enlace. Los archivos aplazados se conservan en cola. [API de envíos de Left to Solve](https://lefttosolve.com/api/submit)

## Progreso y pasos de reducción

### Modo enfoque y equipo de agentes

El modo `--enfoque` trabaja un problema principal a la vez y favorece las rutas de reducción con menos hipótesis pendientes. Con `--create-pr` hace un solo intento de publicar una prueba que acaba de verificar. Las pruebas verificadas de sesiones anteriores y los envíos aplazados quedan en disco. `--problema ID` fija el primer problema. Con `--intentos 0` el bot sigue buscando otro problema cuando completa una prueba directa o las hipótesis pendientes de una reducción principal.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py ejecutar \
  --repo ../oma-trabajo --modelo gpt-6.2-sol --razonamiento-alto \
  --perfil-codex "$HOME/.codex-lts-1" --perfil-codex "$HOME/.codex-lts-2" \
  --enfoque --equipo 10 --intentos 0 --max-dificultad 60 --minutos-lean 0 --create-pr --progreso
```

En la primera ronda, un formalizador y hasta nueve especialistas trabajan al mismo tiempo sobre el mismo objetivo. Con dos perfiles y diez agentes se asignan cinco a cada cuenta. Las consultas tienen hasta 90 segundos y las ideas se guardan conforme llegan. El formalizador usa esas ideas en las siguientes rondas. Lean ejecuta una comprobación oficial por candidato. `--equipo 1` usa solo el formalizador.

Desde otra terminal, inicia el panel del equipo y abre [localhost:8766](http://localhost:8766).

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py panel-enfoque --repo ../oma-trabajo
```

El panel muestra el objetivo actual, la ruta, los tiempos por agente, las fases de Codex, Lean y GitHub, las sugerencias y los enlaces a los PR.

En **Elegir problema o paso** puedes buscar por título o pegar un ID o enlace de Left to Solve. Seleccionar un paso como `oeis-a001570.R1.H1` dirige el equipo a esa hipótesis. El modo enfoque omite los objetivos ya intentados salvo que elijas un reintento en el panel. Marca **Seguir reintentando el objetivo elegido** al asignar un objetivo para iniciar otro intento tras 30 segundos si el anterior no obtuvo una prueba y sigue disponible. La opción empieza desactivada y solo vale para esa selección. **Detener reintentos** deja terminar el intento en curso. También puedes pulsar **Reintentar este paso** o **Reintentar este problema** para una sola vuelta.

Cada intento usa el presupuesto de `--minutos` para Codex, incluidas las rondas de reparación, y conserva los avances. Al verificar una prueba directa, completar una reducción principal o verificar un paso elegido directamente, el bot vuelve a la selección automática. Las comprobaciones de disponibilidad y de PR se aplican antes de cada intento.

Cuando confirma la nueva selección, el bot interrumpe el objetivo anterior y conserva los avances guardados. Si ya había enviado una solicitud de creación de PR a GitHub, esa solicitud puede completarse. Cuando se agotan las opciones para un problema elegido y sigue pendiente, el panel permite elegir otro objetivo o pulsar **Volver a automático**.

### Monitor general

A partir de esta versión, el bot guarda el estado de los problemas en curso automáticamente. Deja `ejecutar` abierto y usa otra terminal de Ubuntu para iniciar el panel desde la carpeta del bot.

```bash
python3 tools/lefttosolve-bot/lefttosolve_bot.py panel --repo ../oma-trabajo
```

Abre [localhost:8765](http://localhost:8765) en el navegador de Windows. El panel local muestra la fase, la cuenta y el tiempo de cada problema. En el historial puedes filtrar pruebas y reducciones por tipo y buscar por ID o por el nombre del archivo Lean. Cada resultado enviado tiene un enlace a su recibo de Left to Solve o a su PR de GitHub. Ctrl+C en la terminal del panel lo cierra.

Añade `--progreso` para ver cuándo Codex busca una prueba, cuándo espera a Lean y cuándo pasa a GitHub. Los mensajes periódicos indican qué fase sigue activa. El sitio también muestra las reservas activas. [Left to Solve en vivo](https://lefttosolve.com/live)

Añade `--incluir-pasos` para incluir hipótesis pendientes de reducciones aceptadas. El bot usa la dificultad del problema original para aplicar el límite. Cada lote ofrece primero los pasos de menos puntos y, en caso de empate, los de enunciado Lean más corto. Después ofrece los problemas completos disponibles del mismo lote. Para el envío de un paso, el bot comprueba que apunta a la misma hipótesis y que el archivo de reducción de `main` coincide con el que leyó Lean al verificar.

Combina `--incluir-pasos --cola-local` para preparar antes las asignaciones. El bot lee las hipótesis en el checkout y consulta el mapa del sitio en conjunto. Ordena los pasos de cada lote por la longitud del enunciado Lean y envía el primer lote disponible a las cuentas. GitHub comprueba los PR pendientes y Left to Solve confirma cada reserva. Si el mapa falla, el bot vuelve a la búsqueda normal.

El bot necesita que el checkout de Lean contenga la reducción aceptada. Para incorporar reducciones recientes, actualiza el checkout con `git -C ../oma-trabajo pull --ff-only` desde la carpeta del bot.

[Guía oficial para conectar un agente a Left to Solve](https://lefttosolve.com/join).
