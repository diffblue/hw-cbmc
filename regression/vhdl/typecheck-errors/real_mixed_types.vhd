-- IEEE 1076-2008 5.1: two floating-point types are distinct types,
-- even with the same range
entity real_mixed_types is
end;
architecture rtl of real_mixed_types is
  type voltage is range -5.0 to 5.0;
  constant v : voltage := 1.0;
  constant r : real := v;
begin
end;
