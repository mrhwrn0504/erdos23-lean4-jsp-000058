module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1802,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0600_valid : lpqSparseCertificateCheck lpqOrder10Cert0600 = true := by
  decide +kernel

def lpqOrder10Cert0601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1804,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0601_valid : lpqSparseCertificateCheck lpqOrder10Cert0601 = true := by
  decide +kernel

def lpqOrder10Cert0602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1805,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (477, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0602_valid : lpqSparseCertificateCheck lpqOrder10Cert0602 = true := by
  decide +kernel

def lpqOrder10Cert0603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1806,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 5), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0603_valid : lpqSparseCertificateCheck lpqOrder10Cert0603 = true := by
  decide +kernel

def lpqOrder10Cert0604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1808,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0604_valid : lpqSparseCertificateCheck lpqOrder10Cert0604 = true := by
  decide +kernel

def lpqOrder10Cert0605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1809,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0605_valid : lpqSparseCertificateCheck lpqOrder10Cert0605 = true := by
  decide +kernel

def lpqOrder10Cert0606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1811,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0606_valid : lpqSparseCertificateCheck lpqOrder10Cert0606 = true := by
  decide +kernel

def lpqOrder10Cert0607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1813,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 1), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0607_valid : lpqSparseCertificateCheck lpqOrder10Cert0607 = true := by
  decide +kernel

def lpqOrder10Cert0608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1815,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0608_valid : lpqSparseCertificateCheck lpqOrder10Cert0608 = true := by
  decide +kernel

def lpqOrder10Cert0609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1818,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0609_valid : lpqSparseCertificateCheck lpqOrder10Cert0609 = true := by
  decide +kernel

def lpqOrder10Cert0610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1819,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0610_valid : lpqSparseCertificateCheck lpqOrder10Cert0610 = true := by
  decide +kernel

def lpqOrder10Cert0611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1820,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0611_valid : lpqSparseCertificateCheck lpqOrder10Cert0611 = true := by
  decide +kernel

def lpqOrder10Cert0612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1821,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0612_valid : lpqSparseCertificateCheck lpqOrder10Cert0612 = true := by
  decide +kernel

def lpqOrder10Cert0613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1826,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0613_valid : lpqSparseCertificateCheck lpqOrder10Cert0613 = true := by
  decide +kernel

def lpqOrder10Cert0614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1827,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0614_valid : lpqSparseCertificateCheck lpqOrder10Cert0614 = true := by
  decide +kernel

def lpqOrder10Cert0615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1829,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0615_valid : lpqSparseCertificateCheck lpqOrder10Cert0615 = true := by
  decide +kernel

def lpqOrder10Cert0616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1830,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0616_valid : lpqSparseCertificateCheck lpqOrder10Cert0616 = true := by
  decide +kernel

def lpqOrder10Cert0617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1838,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0617_valid : lpqSparseCertificateCheck lpqOrder10Cert0617 = true := by
  decide +kernel

def lpqOrder10Cert0618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1840,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0618_valid : lpqSparseCertificateCheck lpqOrder10Cert0618 = true := by
  decide +kernel

def lpqOrder10Cert0619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1849,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 5), (3, 5), (4, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0619_valid : lpqSparseCertificateCheck lpqOrder10Cert0619 = true := by
  decide +kernel

def lpqOrder10Cert0620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1850,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0620_valid : lpqSparseCertificateCheck lpqOrder10Cert0620 = true := by
  decide +kernel

def lpqOrder10Cert0621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1855,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 9), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0621_valid : lpqSparseCertificateCheck lpqOrder10Cert0621 = true := by
  decide +kernel

def lpqOrder10Cert0622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1856,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (4, 6), (5, 6), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0622_valid : lpqSparseCertificateCheck lpqOrder10Cert0622 = true := by
  decide +kernel

def lpqOrder10Cert0623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(4, 6), (5, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0623_valid : lpqSparseCertificateCheck lpqOrder10Cert0623 = true := by
  decide +kernel

end Erdos23
