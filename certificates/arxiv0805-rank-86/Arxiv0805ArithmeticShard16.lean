import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch0 : allBelow (fun i => checkJointRow (0+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch1 : allBelow (fun i => checkJointRow (25+i)) 25 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkJointBatch2 : allBelow (fun i => checkJointRow (50+i)) 25 = true := by decide
end RankCertificate
