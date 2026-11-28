import Arxiv0805FastRows

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rCut6 : allBelow (fun j => decide (jointWord (300+j) = fastResidualWords (300+j))) 50 = true := by decide
end RankCertificate
