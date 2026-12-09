-- IEEE 1076-2008 9.3.6, 5.2.1: the rounded value of a conversion to an
-- integer subtype must be in its range
entity real_to_integer_range is
end;
architecture rtl of real_to_integer_range is
  constant n : natural := integer(-0.5);
begin
end;
