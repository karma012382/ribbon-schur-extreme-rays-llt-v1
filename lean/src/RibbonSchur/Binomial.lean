import Init
set_option genInjectivity false
set_option genCtorIdx false
namespace RibbonSchur.Binomial

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | r+1, d+1 => choose r d + choose r (d+1)

end RibbonSchur.Binomial
