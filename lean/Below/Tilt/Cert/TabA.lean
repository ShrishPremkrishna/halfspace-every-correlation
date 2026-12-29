import Below.Tilt.Cert.Sound

/-! The rows below .002 and above .28. Right end of each row in 1/100000, cells of `z` in 1/10000. -/
namespace Every.Tilt.Cert
def rowsZ : List (ℕ × List ℕ) := [(200, [3750, 10000])]
theorem rowsZ_ok : runs 0 0 rowsZ = true := by decide +kernel
theorem rowsZ_end : ends rowsZ = true := by decide +kernel
def rowsH : List (ℕ × List ℕ) := [(29000, [3750, 8437, 10000]),
  (30500, [3750, 10000]),
  (32750, [3750, 10000]),
  (37250, [3750, 8437, 10000]),
  (44000, [3750, 10000]),
  (54125, [3750, 10000]),
  (69312, [3750, 10000]),
  (92092, [3750, 10000]),
  (100000, [3750, 10000])]
theorem rowsH_ok : runs 2 28000 rowsH = true := by decide +kernel
theorem rowsH_end : ends rowsH = true := by decide +kernel
end Every.Tilt.Cert
