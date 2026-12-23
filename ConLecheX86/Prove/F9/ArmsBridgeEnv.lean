import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Env.InstallQuot
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Prove.F9.ArmsRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole

namespace ConLecheX86.Prove.F9.Arms.BridgeEnv

open ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.Store (StoreCells StoreImgOK StoreAcc StoreImg)
open ConLecheX86.Prove.Env (EnvCells EnvRep CRecAt EnvAcc EnvImg FindArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt u32At lpsWords)

variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-! ## The consequence rule with the inner contract's `res` in the post step -/

/-! ## The arms' post, built from the model's answer -/

/-! ## The view's pure part, read off the pre -/

/-! ## env_find -/

/-! ## lps_nodup -/

omit [XHost] in
/-- A word of the slice is the word of the whole list. -/
theorem getD_slice (ws : List (BitVec 64)) (l k j : Nat) (hj : j < k) :
    ((ws.drop l).take k).getD j 0#64 = ws.getD (l + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hj]

omit [XHost] in
/-- lps_nodup's answer: `rax = 1` or `0` as `b`, so `eax ≠ 0` exactly when `b`. -/
theorem resZ_of_if {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec = (if b then 1#64 else 0#64)) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  rw [h]; cases b <;> decide

def quotAfter (g : DG O) (img2 : StoreImg) (vi1 : ConLecheX86.Prove.Store.StoreTImg) (e2 : EnvImg)
    (lr' : BitVec 64) (o' : O.O) : DG O :=
  ⟨⟨img2, vi1, { e2 with off := g.w.env.off ++ [g.w.env.et] }, { g.w.kept with lr := lr' }, g.w.hs⟩,
    g.lim, g.phi, o'⟩

def InstallQuotWholeGap : Prop :=
  ∀ (O : Outer) (S B : BitVec 64) (σ σ' : St) (g : DG O) (o' : O.O) (q : QuotKind) (cv : CValH)
    (c : CInfoH) (st1 : Store) (img1 : StoreImg) (vi1 : ConLecheX86.Prove.Store.StoreTImg) (img2 : StoreImg)
    (e2 : EnvImg),
    PureW O S B σ g → AccW S B →
    ConLecheX86.Prove.F9.IfaceWhole.LiveN σ cv.name → ConLecheX86.Prove.F9.IfaceWhole.LiveE σ cv.type →
    KW.quotPinHitH σ.rs.store q cv = some true →
    KW.quotPredsOkH σ.rs.store (fvW σ).wk (fvW σ) q = some true →
    KW.quotFormOkH σ.rs.store (fvW σ).wk (fvW σ) q cv = some true →
    quotAtH σ.rs.store q cv = some (c, st1) → StoreImgOK st1 img1 → wT.ok st1 img1 vi1 → wT.acc S vi1 →
    wTGeom g.w.tv vi1 → ConLecheX86.Compose.Bridge.FreshFrom σ.rs.store st1 img1 →
    ConLecheX86.Prove.Store.Grow g.w.img img1 → σ.env.declared st1 c.cv.name = false →
    EnvRep st1 (EnvV.ofT σ.env σ.wk) img1 g.w.env →
    ConLecheX86.Prove.Env.InstallQuot.PushOK img1 g.w.env c img2 e2 →
    installBasisH CW c { σ with core := CW.withStore σ.core st1 } = .ok ((), σ') →
    O.grows σ g.o σ' o' →
    PureW O S B σ' (quotAfter O g img2 vi1 e2
        (ConLecheX86.Prove.Env.LitRes.litWord g.w.kept.lr img2.ws g.w.hs c.cv.name) o') ∧
      GrowsW O σ g σ' (quotAfter O g img2 vi1 e2
        (ConLecheX86.Prove.Env.LitRes.litWord g.w.kept.lr img2.ws g.w.hs c.cv.name) o')

/-! ## `env_install_quot`: the bridge under the three open hypotheses -/

end ConLecheX86.Prove.F9.Arms.BridgeEnv
