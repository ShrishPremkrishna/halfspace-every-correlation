import Band.Dual.Cert.SoundA

/-! # Every function of `Fns.lean` encloses its original: norms, signed terms, scalar remainders, the last inequality -/
namespace Every.Band.Dual.Cert
open Real
open scoped Nat
noncomputable section
variable {r z q s C c h m : ℝ} {R Z Q S Cᵢ cᵢ H m' : Iv} {M : Mo} {T : F.Mo}

theorem in_As (hs : In s S) : In (As s) (F.As S) := by unfold As F.As; iv [in_Yo]
theorem in_tO (hM : InM M T) (hC : In C Cᵢ) (hq : In q Q) (l : ℕ) : In (tO M C q l) (F.tO T Cᵢ Q l) := by
  unfold tO F.tO; iv [hM.ab, in_As]
theorem in_nO (hM : InM M T) (hC : In C Cᵢ) (hq : In q Q) : In (nO M C q) (F.nO T Cᵢ Q) :=
  (((In.sum (fun l => in_tO hM hC hq (l + 1)) 12).add ((In.ofNat 8).mul (in_tO hM hC hq 13))).sqrt).add (hM.tl hq hC.sqrt)
theorem in_nO1 (hM : InM M T) (hC : In C Cᵢ) (hq : In q Q) : In (nO1 M C q) (F.nO1 T Cᵢ Q) := (in_tO hM hC hq 0).sqrt.add (hM.tl hq hC.sqrt)
theorem in_tS (hM : InM M T) (hm : In m m') (hC : In C Cᵢ) (hq : In q Q) (l : ℕ) : In (tS M m C q l) (F.tS T m' Cᵢ Q l) := by
  unfold tS F.tS; iv [hM.ab, in_Yo]
theorem in_nS (hM : InM M T) (hm : In m m') (hC : In C Cᵢ) (hq : In q Q) : In (nS M m C q) (F.nS T m' Cᵢ Q) :=
  (((In.sum (in_tS hM hm hC hq) 13).add ((In.ofNat 8).mul (in_tS hM hm hC hq 13))).sqrt).add (hM.tl hq hC.sqrt)
theorem in_eX (hr : In r R) (hC : In C Cᵢ) : In (eX r C) (F.eX R Cᵢ) := by unfold eX F.eX; iv [in_mm, in_et]
theorem in_qX (hr : In r R) (hC : In C Cᵢ) : In (qX r C) (F.qX R Cᵢ) := by unfold qX F.qX; iv [in_mm]
theorem in_tX (hr : In r R) (hC : In C Cᵢ) (l : ℕ) : In (tX r C l) (F.tX R Cᵢ l) := by
  unfold tX F.tX; iv [(in_pT hr).ab, in_qX, in_eX]
theorem in_nX (hr : In r R) (hC : In C Cᵢ) : In (nX r C) (F.nX R Cᵢ) := by
  have t := in_tX hr hC
  have u := In.sum t 9
  unfold nX F.nX; iv [t, (in_pT hr).tl, in_mm, in_et, in_pp]
theorem in_nL (hr : In r R) (hC : In C Cᵢ) : In (nL r C) (F.nL R Cᵢ) := by unfold nL F.nL; iv [in_k0, in_uz]

/-! ## The signed terms -/
theorem in_s15 (hC : In C Cᵢ) {f : ℕ → ℝ} {G : ℕ → Iv} (h : ∀ i, In (f i) (G i)) : In (s15 C f) (F.s15 Cᵢ G) := by unfold s15 F.s15; iv [h]
theorem in_sA (hr : In r R) (hC : In C Cᵢ) : In (sA r C) (F.sA R Cᵢ) := by
  have t := in_s15 hC ((in_pA hr).ng In.one)
  unfold sA F.sA; iv [t, in_k0, (in_pA hr).ps, (in_pA hr).st]
theorem in_sA' (hr : In r R) (hC : In C Cᵢ) : In (sA' r C) (F.sA' R Cᵢ) := by unfold sA' F.sA'; iv [in_k0, (in_pA hr).ps, (in_pA hr).sg]
theorem in_sD (hr : In r R) (hC : In C Cᵢ) : In (sD r C) (F.sD R Cᵢ) := by
  have t := in_s15 hC ((in_oD hr).sg In.one)
  unfold sD F.sD; iv [t, in_k0, (in_oD hr).st]
theorem in_bT (hm : In m m') : In (bT m) (F.bT m') := by unfold bT F.bT; iv
theorem in_sT (hr : In r R) (hC : In C Cᵢ) : In (sT r C) (F.sT R Cᵢ) := by
  unfold sT F.sT; dsimp only; iv [in_k0, in_mm, in_bT, (in_pT hr).ps, (in_pT hr).ng, (in_pT hr).st]

/-! ## The scalar remainders and collisions -/
theorem in_gT (hr : In r R) (hC : In C Cᵢ) : In (gT r C) (F.gT R Cᵢ) := by unfold gT F.gT; iv [in_Ko, in_k0, in_ud, in_pp, in_mm]
theorem in_f0 (hr : In r R) (hC : In C Cᵢ) : In (f0 r C) (F.f0 R Cᵢ) := by unfold f0 F.f0 ftl F.ftl; iv [in_Ko, in_k0, in_ud]
theorem in_fD (hr : In r R) (hC : In C Cᵢ) : In (fD r C) (F.fD R Cᵢ) := by unfold fD F.fD; iv [in_f0, in_pp]
theorem in_fA (hr : In r R) (hC : In C Cᵢ) : In (fA r C) (F.fA R Cᵢ) := by unfold fA F.fA; iv [in_f0, in_pp]
theorem in_l3one (hr : In r R) (hz : In z Z) (hh : In h H) : In (l3one r z h) (F.l3one R Z H) := by unfold l3one F.l3one; iv [in_Ko, in_ud, in_pp]
theorem in_l4one (hr : In r R) (hz : In z Z) (hh : In h H) : In (l4one r z h) (F.l4one R Z H) := by
  unfold l4one F.l4one; dsimp only; iv [in_Ko, in_ud, in_pp]
theorem in_l3 (hr : In r R) : In (l3 r) (F.l3 R) := by unfold l3 F.l3; iv [in_l3one]
theorem in_l4 (hr : In r R) : In (l4 r) (F.l4 R) := by unfold l4 F.l4; iv [in_l4one]
theorem in_aj (l : ℕ) : In (aj l) (F.aj l) := by unfold aj F.aj; iv [in_Ko]
theorem in_mj (hC : In C Cᵢ) (l : ℕ) : In (mj C l) (F.mj Cᵢ l) := by unfold mj F.mj; iv
theorem in_lH (hr : In r R) (hC : In C Cᵢ) : In (lH r C) (F.lH R Cᵢ) := by
  have t : In (∑ l ∈ Finset.range 3, aj l * min (be r * (1 / 4) ^ l) (pp r ^ l) * mj C l) _ :=
    In.sum (fun l => ((in_aj l).mul ((show In _ ((F.be R).mul (((Iv.nat 1).div (.nat 4)).pow l)) by iv [in_be]).min ((in_pp hr).pow l))).mul (in_mj hC l)) 3
  unfold lH F.lH; iv [t, in_Ko, in_be]

/-! ## What is left -/
theorem in_hh (hr : In r R) : In (hh r) (F.hh R) := by unfold hh F.hh; iv [in_pp]
theorem in_rh (hr : In r R) : In (rh r) (F.rh R) := by unfold rh F.rh; iv [in_hh, in_dd, in_be]
theorem in_hden (hr : In r R) : In (hden r) (F.hden R) := by unfold hden F.hden; iv [in_Dl, in_rh]
theorem in_nY (hr : In r R) (hC : In C Cᵢ) : In (nY r C) (F.nY R Cᵢ) := by unfold nY F.nY; iv [in_nO, in_pA, in_pp]
theorem in_base (hr : In r R) (hC : In C Cᵢ) : In (base r C) (F.base R Cᵢ) := by
  unfold base F.base; iv [in_Ko, in_ud, in_mm, in_nX, in_Dl, in_be, in_sT, in_gT]
theorem in_prL (hr : In r R) (hC : In C Cᵢ) (hc : In c cᵢ) : In (prL r C c) (F.prL R Cᵢ cᵢ) := by
  unfold prL F.prL; iv [in_nO1, in_nO, in_pA, in_pT, in_nS, in_nY, in_Dl, in_dd, in_mm, in_be, in_hden]
theorem in_gapL (hr : In r R) (hC : In C Cᵢ) (hc : In c cᵢ) : In (gapL r C c) (F.gapL R Cᵢ cᵢ) := by
  unfold gapL F.gapL; iv [in_base, in_prL, in_sA, in_fA, in_l3, in_sA', in_l4]
theorem in_eH (hr : In r R) (hC : In C Cᵢ) : In (eH r C) (F.eH R Cᵢ) := in_nO (in_oD hr) hC (by iv [in_pp])
theorem in_wH (hr : In r R) (hC : In C Cᵢ) : In (wH r C) (F.wH R Cᵢ) := by unfold wH F.wH; iv [in_pp, in_nL]
theorem in_qH (hr : In r R) (hC : In C Cᵢ) : In (qH r C) (F.qH R Cᵢ) := by unfold qH F.qH; iv [in_nS, in_pT, in_mm, in_Dl]
theorem in_prH (hr : In r R) (hC : In C Cᵢ) (hc : In c cᵢ) : In (prH r C c) (F.prH R Cᵢ cᵢ) := by
  unfold prH F.prH; iv [in_nO1, in_oD, in_pp, in_eH, in_wH, in_qH, in_be, in_hh, in_dd, in_k0, in_ud]
theorem in_gapH (hr : In r R) (hC : In C Cᵢ) (hc : In c cᵢ) : In (gapH r C c) (F.gapH R Cᵢ cᵢ) := by
  unfold gapH F.gapH; iv [in_base, in_prH, in_sD, in_fD, in_lH, in_Dl]
end
end Every.Band.Dual.Cert
