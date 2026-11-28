import Arxiv0805FastRows

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rCut9 : allBelow (fun j => decide (jointWord (450+j) = fastResidualWords (450+j))) 50 = true := by decide
end RankCertificate
