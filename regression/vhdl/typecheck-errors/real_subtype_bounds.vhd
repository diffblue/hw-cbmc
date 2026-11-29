-- IEEE 1076-2008 5.2.1: the bounds of a range constraint belong to the
-- subtype being constrained
entity real_subtype_bounds is
end;
architecture rtl of real_subtype_bounds is
  subtype unit_interval is real range 0.0 to 1.0;
  subtype wider is unit_interval range 0.0 to 2.0;
begin
end;
