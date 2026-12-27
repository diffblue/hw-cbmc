-- IEEE 1076-1993 8.4 and 9.5.1: the conditional form of the signal
-- assignment is a concurrent statement only; a sequential signal
-- assignment has a single waveform. (IEEE 1076-2008 10.5.3 adds the
-- sequential conditional signal assignment.)
entity conditional_assignment_in_process is
  port(a : in bit; o : out bit);
end;
architecture rtl of conditional_assignment_in_process is
begin
  process(a)
  begin
    o <= '1' when a = '1' else '0'; -- illegal in VHDL-93
  end process;
end;
