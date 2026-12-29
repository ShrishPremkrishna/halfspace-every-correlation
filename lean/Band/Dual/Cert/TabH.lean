import Band.Dual.Cert.Rows

/-! The cells, checked by the kernel. -/
namespace Every.Band.Dual.Cert
/-- `[1270, 1300]/2000`, 3 cells, least value about 0.0025. -/
theorem tab2 : F.run true 400 7671 1270 [1280, 1294, 1300] = true := by decide +kernel
/-- `[1300, 1414]/2000`, 6 cells, least value about 0.0025. -/
theorem tab3 : F.run true 400 9220 1300 [1315, 1334, 1354, 1374, 1394, 1414] = true := by decide +kernel
/-- `[1414, 1500]/2000`, 5 cells, least value about 0.0093. -/
theorem tab4 : F.run true 400 11121 1414 [1434, 1454, 1474, 1494, 1500] = true := by decide +kernel
/-- `[1500, 1600]/2000`, 5 cells, least value about 0.0135. -/
theorem tab5 : F.run true 300 11370 1500 [1520, 1540, 1560, 1580, 1600] = true := by decide +kernel
/-- `[1600, 1660]/2000`, 3 cells, least value about 0.0108. -/
theorem tab6 : F.run true 245 12258 1600 [1620, 1640, 1660] = true := by decide +kernel
/-- `[1660, 1700]/2000`, 2 cells, least value about 0.0096. -/
theorem tab7 : F.run true 205 12057 1660 [1680, 1700] = true := by decide +kernel
/-- `[1700, 1750]/2000`, 3 cells, least value about 0.0068. -/
theorem tab8 : F.run true 165 12086 1700 [1720, 1740, 1750] = true := by decide +kernel
/-- `[1750, 1780]/2000`, 2 cells, least value about 0.0069. -/
theorem tab9 : F.run true 130 11546 1750 [1770, 1780] = true := by decide +kernel
/-- `[1780, 1800]/2000`, 2 cells, least value about 0.0062. -/
theorem tab10 : F.run true 110 11242 1780 [1798, 1800] = true := by decide +kernel
end Every.Band.Dual.Cert
