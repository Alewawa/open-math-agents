import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch18 : allBelow (fun i => checkJointRow (450+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch19 : allBelow (fun i => checkJointRow (475+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch20 : allBelow (fun i => checkJointRow (500+i)) 25 = true := by decide
end RankCertificate
