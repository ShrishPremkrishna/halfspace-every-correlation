import Band.Dual.Cert.Rows

/-! The cells, checked by the kernel. -/
namespace Every.Band.Dual.Cert
/-- `[1000, 1200]/2000`, 11 cells, least value about 0.0026. -/
theorem tab0 : F.run false 500 7475 1000 [1020, 1040, 1060, 1080, 1100, 1120, 1140, 1160, 1178, 1192, 1200] = true := by decide +kernel
/-- `[1200, 1270]/2000`, 5 cells, least value about 0.0030. -/
theorem tab1 : F.run false 400 7671 1200 [1220, 1240, 1255, 1266, 1270] = true := by decide +kernel
end Every.Band.Dual.Cert
