import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch3 : allBelow (fun i => checkJointRow (75+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch4 : allBelow (fun i => checkJointRow (100+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch5 : allBelow (fun i => checkJointRow (125+i)) 25 = true := by decide
end RankCertificate
