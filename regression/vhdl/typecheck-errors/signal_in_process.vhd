-- IEEE 1076-2008 11.3: process_declarative_item does not include signal
-- declarations (likewise 1076-1993 9.2).
entity signal_in_process is
  port(a : in bit; o : out bit);
end;
architecture rtl of signal_in_process is
begin
  process(a)
    signal s : bit; -- illegal: no signal declarations in a process
  begin
    s <= a;
    o <= s;
  end process;
end;
