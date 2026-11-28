import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch9 : allBelow (fun i => checkJointRow (225+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch10 : allBelow (fun i => checkJointRow (250+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch11 : allBelow (fun i => checkJointRow (275+i)) 25 = true := by decide
end RankCertificate
