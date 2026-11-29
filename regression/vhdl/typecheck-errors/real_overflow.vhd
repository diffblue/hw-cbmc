-- IEEE 1076-2008 5.2.5.2: the result of a static expression must be in
-- the range of real
entity real_overflow is
end;
architecture rtl of real_overflow is
  constant huge : real := 1.0E300 * 1.0E300;
begin
end;
