import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch15 : allBelow (fun i => checkJointRow (375+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch16 : allBelow (fun i => checkJointRow (400+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch17 : allBelow (fun i => checkJointRow (425+i)) 25 = true := by decide
end RankCertificate
