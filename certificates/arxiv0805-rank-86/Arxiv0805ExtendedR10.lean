import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rCut10 : allBelow (fun j => decide (jointWord (500+j) = residualWords (500+j))) 50 = true := by decide
end RankCertificate
