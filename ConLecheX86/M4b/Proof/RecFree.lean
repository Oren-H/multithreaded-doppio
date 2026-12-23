module

public import ConLecheX86.M4a.HeadEnv
public import ConLeche.Kernel.Inductives.BlockInstall

public section

namespace ConLecheX86.Model

open ConLeche

theorem recFree_consSumCtors (nP : Nat) (T : Name) : ∀ (cs : List (ConstantVal × Nat)) {env : Env}, RecFree env → RecFree (consSumCtors nP T cs env)
  | [], _, h => h
  | _ :: cs, _, h => recFree_consSumCtors nP T cs (h.cons (fun _ _ _ _ _ e => nomatch e))

theorem recFree_consBlockCtors (nP : Nat) : ∀ (gs : List (Name × List (ConstantVal × Nat))) {env : Env}, RecFree env → RecFree (consBlockCtors nP gs env)
  | [], _, h => h
  | (T, cs) :: gs, _, h => recFree_consBlockCtors nP gs (recFree_consSumCtors nP T cs h)

theorem recFree_consBlockRecsBare (p : BlockShape) : ∀ (rs : List (ConstantVal × Nat)) (m : Nat) {env : Env}, RecFree env →
    (∀ t ∈ rs, reservedRecName t.1.name = false) → RecFree (consBlockRecsBare p m rs env)
  | [], _, _, h, _ => h
  | (cv, _) :: rs, m, _, h, hn =>
    recFree_consBlockRecsBare p rs (m + 1) (h.cons (fun _ _ _ _ _ _ => natOpName_of_reservedRec (hn _ List.mem_cons_self)))
      (fun t ht => hn t (List.mem_cons_of_mem _ ht))

end ConLecheX86.Model
