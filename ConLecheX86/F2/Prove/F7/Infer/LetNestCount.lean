import ConLecheX86.F2.Prove.F7.Infer.LetNestCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (StOK BRest bKCells_eq blive_facts tag_word)

theorem lunit_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have e : ((us.getD (j + 1) 0#32) ++ (us.getD j 0#32)).toNat = (pack a b).toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0#32).isLt, Nat.shiftLeft_eq] at e
  have h1 := (us.getD j 0#32).isLt
  have h2 := (us.getD (j + 1) 0#32).isLt
  have hp : (pack a b).toNat = a + 2 ^ 32 * b := by
    delta pack
    rw [BitVec.toNat_ofNat]
    omega
  rw [hp] at e
  constructor
  · apply BitVec.eq_of_toNat_eq
    show (us.getD j 0#32).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    show (us.getD (j + 1) 0#32).toNat = _
    rw [BitVec.toNat_ofNat]; omega

/-- A unit read (`movl c(%r15,%r,4)`), zero-extended into the 64-bit register. -/
theorem lunit_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

/-- A let's three fields in the arena: the type at unit `h + 2`, the value at `h + 3`, the body at `h + 6`; its children are live and below
it, and its eight units lie inside the arena. -/
theorem let_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {ty v b : Handle}
    (hv : st.viewE? h = some (.letE ty v b)) :
    (h + 8 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32) ∧ (LiveE st ty ∧ LiveE st v ∧ LiveE st b) ∧
      ((ty : Nat) < 2 ^ 32 ∧ (v : Nat) < 2 ^ 32 ∧ (b : Nat) < 2 ^ 32) ∧
      img.us.getD (h + 2) 0 = BitVec.ofNat 32 ty ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 v ∧
      img.us.getD (h + 6) 0 = BitVec.ofNat 32 b := by
  obtain ⟨-, -, -, hty, hvv, hbb⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.let_kids hok.wf2.toWF hv
  have t32 := (blive_facts hok hty).2.2.2.2
  have v32 := (blive_facts hok hvv).2.2.2.2
  have b32 := (blive_facts hok hbb).2.2.2.2
  obtain ⟨f1, f2⟩ : u64At img.us (h + 2) = pack ty v ∧ u64At img.us (h + 6) = pack b 0 := Bind.fields_of_view hok.arena hv
  obtain ⟨-, hs⟩ := ConLecheX86.F2.Roots.ViewE.viewE_span2 hok.wf2 hok.arena hv
  exact ⟨⟨hs, (blive_facts hok hty).2.2.1⟩, ⟨hty, hvv, hbb⟩, ⟨t32, v32, b32⟩, (lunit_pack f1 t32 v32).1, (lunit_pack f1 t32 v32).2,
    (lunit_pack f2 b32 (by decide)).1⟩

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem r_count {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc cnt tc : Nat) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.count σc xc φc cnt tc) := by
  xenter hk
  have hP := hpre
  obtain ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx,
    hmod, hc1, hcF, hwalk, htc⟩, hvl⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨-, htc3, hlen, htcl, htc32⟩ := blive_facts hrep.1 htc
  have hBw : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 htc
  simp only [RetMem, bKCells_eq]
  rw [← hBs]
  xrun hk
  ·
    rename_i hja
    have hgt : 16777216 < cnt := by simpa [BitVec.ult, hax] using hja
    xcut (.counted σc xc φc cnt tc)
    · exact ⟨hP, htc, Or.inl (by rw [Bind.peelFuel_val]; rw [Bind.peelFuel_val] at hcF; omega)⟩
    · simp only [RetMem, bKCells_eq]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja hne
    rw [hcx] at hne
    have hne' := ntag8 hrep.1.arena hv hne
    xcut (.counted σc xc φc cnt tc)
    · exact ⟨hP, htc, Or.inr (fun ty' v' b' he => by rw [hv] at he; cases he; exact hne' rfl)⟩
    · simp only [RetMem, bKCells_eq]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja heq
    have hle : cnt ≤ 16777216 := by
      have : ¬ 16777216 < cnt := by
        intro hlt
        have : (16777216#64).ult s.regs.rax.toBitVec = true := by simpa [BitVec.ult, hax] using hlt
        rw [this] at hja; cases hja
      omega
    rw [hcx] at heq
    obtain ⟨ty', v', b', he⟩ := tag8 hrep.1.arena hv heq
    subst he
    obtain ⟨⟨hi8, -⟩, ⟨-, -, hb'l⟩, ⟨-, -, hb'32⟩, -, -, hwb⟩ := let_facts hrep.1 hv
    have hi8' : s.regs.rcx.toBitVec.toNat + 8 ≤ xc.img.us.length := by rw [hcx]; exact hi8
    xrun hk
    xcut (.count σc xc φc (cnt + 1) b')
    · refine ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf,
        hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, ?_, ?_, hmod, by omega,
        by rw [Bind.peelFuel_val]; omega, ?_, hb'l⟩, hvl⟩
      · show (s.regs.rax.toBitVec + 1#64).toNat = cnt + 1
        simp only [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rcx.toBitVec.toNat + 6) 0#32)).toNat = b'
        rw [hcx]; exact lunit_val hwb hb'32
      · rw [Nat.add_sub_cancel]
        have := LWalk.snoc hwalk hv
        rwa [show cnt - 1 + 1 = cnt by omega] at this
    · simp only [RetMem, bKCells_eq]
      rw [← hBs]
      xsep hm
    · omega

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
