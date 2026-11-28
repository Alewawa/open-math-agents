import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem coordinatesChecked : allBelow checkCoordinates 86 = true := by decide
end RankCertificate
