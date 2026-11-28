import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch12 : allBelow (fun i => checkJointRow (300+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch13 : allBelow (fun i => checkJointRow (325+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch14 : allBelow (fun i => checkJointRow (350+i)) 25 = true := by decide
end RankCertificate
