-- IEEE 1076-2008 9.2.7: for /, rem and mod "it is an error if the right
-- operand is zero"; the divisor is a static expression over constants.
entity modulo_by_zero is
  port(a : in integer; o : out integer);
end;
architecture rtl of modulo_by_zero is
  constant k : integer := 4;
begin
  o <= a mod (k - 4); -- illegal: the divisor is zero
end;
