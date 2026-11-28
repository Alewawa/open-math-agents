import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem vCut11 : allBelow (fun j => allBelow (checkV (55+j)) 141) 5 = true := by decide
end RankCertificate
