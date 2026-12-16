module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1754,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(347, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0576_valid : lpqSparseCertificateCheck lpqOrder10Cert0576 = true := by
  decide +kernel

def lpqOrder10Cert0577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1755,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 5), (2, 4), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0577_valid : lpqSparseCertificateCheck lpqOrder10Cert0577 = true := by
  decide +kernel

def lpqOrder10Cert0578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1757,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0578_valid : lpqSparseCertificateCheck lpqOrder10Cert0578 = true := by
  decide +kernel

def lpqOrder10Cert0579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1758,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0579_valid : lpqSparseCertificateCheck lpqOrder10Cert0579 = true := by
  decide +kernel

def lpqOrder10Cert0580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1760,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0580_valid : lpqSparseCertificateCheck lpqOrder10Cert0580 = true := by
  decide +kernel

def lpqOrder10Cert0581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1763,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0581_valid : lpqSparseCertificateCheck lpqOrder10Cert0581 = true := by
  decide +kernel

def lpqOrder10Cert0582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1764,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0582_valid : lpqSparseCertificateCheck lpqOrder10Cert0582 = true := by
  decide +kernel

def lpqOrder10Cert0583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1769,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (284, ((49 : ℚ) / (2 : ℚ))), (479, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0583_valid : lpqSparseCertificateCheck lpqOrder10Cert0583 = true := by
  decide +kernel

def lpqOrder10Cert0584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1771,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0584_valid : lpqSparseCertificateCheck lpqOrder10Cert0584 = true := by
  decide +kernel

def lpqOrder10Cert0585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1774,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (413, ((24 : ℚ) / (1 : ℚ))), (479, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0585_valid : lpqSparseCertificateCheck lpqOrder10Cert0585 = true := by
  decide +kernel

def lpqOrder10Cert0586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1776,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0586_valid : lpqSparseCertificateCheck lpqOrder10Cert0586 = true := by
  decide +kernel

def lpqOrder10Cert0587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1780,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0587_valid : lpqSparseCertificateCheck lpqOrder10Cert0587 = true := by
  decide +kernel

def lpqOrder10Cert0588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1782,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0588_valid : lpqSparseCertificateCheck lpqOrder10Cert0588 = true := by
  decide +kernel

def lpqOrder10Cert0589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1783,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0589_valid : lpqSparseCertificateCheck lpqOrder10Cert0589 = true := by
  decide +kernel

def lpqOrder10Cert0590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1784,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (7, 9)],
  demands := [(0, 5), (1, 6), (1, 8), (2, 6), (2, 8), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0590_valid : lpqSparseCertificateCheck lpqOrder10Cert0590 = true := by
  decide +kernel

def lpqOrder10Cert0591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1786,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0591_valid : lpqSparseCertificateCheck lpqOrder10Cert0591 = true := by
  decide +kernel

def lpqOrder10Cert0592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1787,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (8, 9)],
  demands := [(3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0592_valid : lpqSparseCertificateCheck lpqOrder10Cert0592 = true := by
  decide +kernel

def lpqOrder10Cert0593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1788,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0593_valid : lpqSparseCertificateCheck lpqOrder10Cert0593 = true := by
  decide +kernel

def lpqOrder10Cert0594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1789,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0594_valid : lpqSparseCertificateCheck lpqOrder10Cert0594 = true := by
  decide +kernel

def lpqOrder10Cert0595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1790,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (1, 5), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0595_valid : lpqSparseCertificateCheck lpqOrder10Cert0595 = true := by
  decide +kernel

def lpqOrder10Cert0596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1791,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0596_valid : lpqSparseCertificateCheck lpqOrder10Cert0596 = true := by
  decide +kernel

def lpqOrder10Cert0597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1793,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0597_valid : lpqSparseCertificateCheck lpqOrder10Cert0597 = true := by
  decide +kernel

def lpqOrder10Cert0598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1794,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 1), (0, 2), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0598_valid : lpqSparseCertificateCheck lpqOrder10Cert0598 = true := by
  decide +kernel

def lpqOrder10Cert0599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1795,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0599_valid : lpqSparseCertificateCheck lpqOrder10Cert0599 = true := by
  decide +kernel

end Erdos23
