-- IEEE 1076-2008 9.2.7: for /, rem and mod "it is an error if the right
-- operand is zero"; with locally static operands the error is detected
-- during analysis. VESTs tc2254, tc2256.
entity division_by_zero is
  port(o : out integer);
end;
architecture rtl of division_by_zero is
  constant k : integer := 1 / 0; -- illegal: division by zero
begin
  o <= k;
end;
