-- IEEE 1076-2008 5.2.5.2: the range of real is implementation defined;
-- EBMC uses IEEE 754 double precision, and 1.0E400 is beyond it
entity real_literal_range is
end;
architecture rtl of real_literal_range is
  constant huge : real := 1.0E400;
begin
end;
