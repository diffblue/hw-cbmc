-- IEEE 1076-2008 16.3: the function now returns the current simulation
-- time; simulation only
entity now1 is
end;
architecture rtl of now1 is
begin
  process
  begin
    wait for 10 ns;
    assert now = 10 ns;
    wait;
  end process;
end;
