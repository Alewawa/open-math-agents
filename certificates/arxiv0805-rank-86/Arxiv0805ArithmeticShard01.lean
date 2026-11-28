import Arxiv0805ArithmeticCore

namespace RankCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSlice0 : allBelow (checkLocal 0) 141 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSlice1 : allBelow (checkLocal 1) 141 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSlice2 : allBelow (checkLocal 2) 141 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSlice3 : allBelow (checkLocal 3) 141 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSlice4 : allBelow (checkLocal 4) 141 = true := by decide
end RankCertificate
