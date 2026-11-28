import Arxiv0805FastRows

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rCut3 : allBelow (fun j => decide (jointWord (150+j) = fastResidualWords (150+j))) 50 = true := by decide
end RankCertificate
