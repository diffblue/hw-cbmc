-- IEEE 1076-2008 3.2.4 and 11.3: a process in an entity statement part
-- shall be passive, i.e., it shall contain no signal assignment
-- statement (likewise 1076-1993 1.1.3 and 9.2).
entity entity_nonpassive_process is
  port(a : in bit; o : out bit);
begin
  process(a)
  begin
    o <= a; -- illegal: the process is not passive
  end process;
end;
architecture rtl of entity_nonpassive_process is
begin
end;
