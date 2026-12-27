-- IEEE 1076-2008 10.11, 10.12: next and exit statements in a loop
entity loop_exit_next1 is
  port(y : out integer range 0 to 15);
end;
architecture rtl of loop_exit_next1 is
begin
  process
    variable sum : integer := 0;
  begin
    for i in 0 to 7 loop
      next when i = 1;
      exit when i = 4;
      sum := sum + i;
    end loop;
    y <= sum;
    wait;
  end process;
  p1: assert y = 5;
end;
