-- IEEE 1076-2008 10.10: a while loop with a bound that is static after
-- unrolling
entity while_loop1 is
  port(y : out integer range 0 to 15);
end;
architecture rtl of while_loop1 is
begin
  process
    variable i, sum : integer := 0;
  begin
    while i < 4 loop
      sum := sum + i;
      i := i + 1;
    end loop;
    y <= sum;
    wait;
  end process;
  p1: assert y = 6;
end;
