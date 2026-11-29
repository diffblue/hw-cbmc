-- IEEE 1076-2008 11.3: no signal declarations in a process, also for a
-- passive process in an entity statement part (3.2.4).
entity signal_in_process_entity is
  port(a : in bit);
begin
  process(a)
    signal s : bit; -- illegal: no signal declarations in a process
  begin
    assert a = '0' or s = '0';
  end process;
end;
architecture rtl of signal_in_process_entity is
begin
end;
