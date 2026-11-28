import Arxiv0805ArithmeticCore

namespace RankCertificate

def fastResidualWords (r : ℕ) : ℕ :=
  let a := r / 50
  let d := r % 50
  accum (fun k =>
    let z := bitsAt 7 zWord[a]! k
    if z = 0 then 0
    else
      let w := if d < 3 then
        accum (fun j => bitsAt 48 yWord[75+a]! j * sliceV k (47*d+j)) 47
      else
        accum (fun i => bitsAt 48 xSpaced[75+a]! (47*i) * sliceV k (47*i+d-3)) 3
      (z * w) <<< (48*(7*k))) 75

theorem fastResidualWords_eq (r : ℕ) : fastResidualWords r = residualWords r := by
  simp only [fastResidualWords, residualWords, Nat.shiftLeft_eq, pow_mul, bitsAt_eq,
    show (2^48 : ℕ) = base by decide, show (2^7 : ℕ) = 128 by decide]

end RankCertificate
