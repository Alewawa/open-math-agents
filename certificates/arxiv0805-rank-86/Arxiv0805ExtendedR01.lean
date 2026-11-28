import Arxiv0805FastRows

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rCut1 : allBelow (fun j => decide (jointWord (50+j) = fastResidualWords (50+j))) 50 = true := by decide
end RankCertificate
