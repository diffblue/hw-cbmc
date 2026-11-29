-- IEEE 1076-2008 5.2.1: the bounds of a range constraint are of the
-- type being constrained; voltage and real are distinct types
entity real_range_type is
end;
architecture rtl of real_range_type is
  type voltage is range -5.0 to 5.0;
  subtype bad is real range 0.0 to voltage'high;
begin
end;
