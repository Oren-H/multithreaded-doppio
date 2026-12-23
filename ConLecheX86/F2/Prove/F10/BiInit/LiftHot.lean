import X86WP.Mech.Conseq
import ConLecheX86.Prove.F10.BiInit.LiftHot
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MakerC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (rg ac_pre_bv ac_bv_post bvarAcc_of_eq)

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

theorem bin_vc {mk : Store → Handle → Handle → Option (Handle × Store)} {lbl : Int64}
    (node : Handle → Handle → Node) (hmk : ∀ st f a, mk st f a = st.intern2 (node f a))
    (hvg : ∀ f a, inGen (node f a) = false) (hv : ∀ f a i, node f a ≠ .e (.bvar i))
    (h : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 lbl) :
    (mkVC2 storeT2 (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => mk st (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 lbl := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, hvok, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    (BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ GenCells t.noMem.regs.r14.toBitVec y.vi.gen) ∗ emp,
    Entails.refl _, ⟨hok, hn1, hn2, rfl, rfl⟩, hacc.1, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩
  have e := hmk y.st (rg t.noMem.regs.rdi) (rg t.noMem.regs.rsi)
  show (∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜mk y.st (rg t.noMem.regs.rdi) (rg t.noMem.regs.rsi) = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ Grow2 y.img img'⌝ ∗
      StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img') ∗ _ ⊢ _
  rw [e]
  apply hotPost_lift y e hok hvok (hvg _ _) (hv _ _) hacc.2.1
  rfl

theorem app_vc (h : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (mkVC2 storeT2 (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkApp2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  bin_vc (mk := Store.mkApp2) (fun f a => .e (.app f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

theorem lam_vc (h : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (mkVC2 storeT2 (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkLam2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  bin_vc (mk := Store.mkLam2) (fun f a => .e (.lam f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

theorem pi_vc (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (mkVC2 storeT2 (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkForallE2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  bin_vc (mk := Store.mkForallE2) (fun f a => .e (.forallE f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

end ConLecheX86.F2.Prove.F10.BiInit
