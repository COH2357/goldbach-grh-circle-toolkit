import { spawnSync } from 'node:child_process';
import { mkdirSync } from 'node:fs';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const [output, option, ...extra] = process.argv.slice(2);
if (!output || extra.length || (option && option !== '--chirp-65536')) {
  console.error('Usage: node check-lean.mjs OUTPUT_DIR [--chirp-65536]');
  process.exit(2);
}

const sourceDir = join(dirname(fileURLToPath(import.meta.url)), 'lean');
const outputDir = resolve(output);
mkdirSync(outputDir, { recursive: true });
const env = {
  ...process.env,
  LEAN_PATH: [outputDir, process.env.LEAN_PATH].filter(Boolean).join(delimiter),
};
const modules = [
  'PhaseAlgebra', 'BandInterpolation', 'BandedDirichlet', 'ChirpHornerMath',
  'CompactWindow', 'GridInterpolation', 'PackedChirp', 'PackedConvolution', 'PhaseFixed', 'Check',
];
if (option) modules.push('CheckChirp65536');
for (const name of modules) {
  console.log(`Checking ${name}`);
  const args = [`--root=${sourceDir}`, '-o', join(outputDir, `${name}.olean`), join(sourceDir, `${name}.lean`)];
  const result = spawnSync(process.env.LEAN_BIN || 'lean', args, { env, stdio: 'inherit', windowsHide: true });
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
}
