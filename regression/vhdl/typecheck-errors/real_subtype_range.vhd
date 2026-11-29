-- IEEE 1076-2008 5.2.1: a static value must belong to the subtype
entity real_subtype_range is
end;
architecture rtl of real_subtype_range is
  subtype unit_interval is real range 0.0 to 1.0;
  constant too_big : unit_interval := 1.5;
begin
end;
