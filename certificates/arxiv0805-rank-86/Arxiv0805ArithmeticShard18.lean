import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch6 : allBelow (fun i => checkJointRow (150+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch7 : allBelow (fun i => checkJointRow (175+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch8 : allBelow (fun i => checkJointRow (200+i)) 25 = true := by decide
end RankCertificate
