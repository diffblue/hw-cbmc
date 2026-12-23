-- IEEE 1076-1993 9.5.2: the selected signal assignment is a concurrent
-- statement; a sequential signal assignment (8.4) has a single waveform.
-- (IEEE 1076-2008 10.5.4 adds the sequential selected signal assignment.)
entity selected_assignment_in_process is
  port(s : in bit; o : out bit);
end;
architecture rtl of selected_assignment_in_process is
begin
  process(s)
  begin
    with s select -- illegal in VHDL-93
      o <= '1' when '0',
           '0' when others;
  end process;
end;
